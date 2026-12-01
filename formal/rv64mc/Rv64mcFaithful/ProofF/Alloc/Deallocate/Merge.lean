/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate.Merge

  `deallocate`'s merge loop (`Cursor::try_merge_next_n`, label 78, program counter 156) is total against
  `mergeNext`: from its head with `k` merges left (`MInv`), the run returns with `deallocate`'s postcondition. Each
  iteration reads the cursor's header; with no next hole it grows the cursor to the heap's end where
  `check_merge_top` says and returns; where the next hole touches it merges the two, else it moves to the next hole,
  and it returns once `k` iterations are done. `Total.loop` with `k` as the measure.

  ## Main definitions

  * `CtxD`, `AbortsH`, `MGhost`, `MInv`

  ## Main results

  * `CtxD.nums`, `CtxD.ptr`, `checkMergeBottom_eq`: the entry's facts; `check_merge_bottom` the identity under
    `DeallocPreC`
  * `CtxD.post`, `CtxD.merge`: a return's postcondition; a merge's memory
  * `memNat_set_if`, `ite_of_pos`, `ite_of_neg`, `mem_rd`: reading `memNat` through stores
  * `mergeBody`, `mergeT`
-/

import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Alloc.Deallocate.MergeMem
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Common
import Rv64mc.GenF.Tmpl.LinkedListAllocator.Hole.HoleList.Deallocate
import Rv64mc.Tactic.SymT

namespace Rv64mc.ProofF.Alloc.Deallocate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.Deallocate (Link tmpl)

/-- The entry's facts the parts of `deallocate`'s proof read: the precondition, the windows, the static data, the
stack (80 bytes of frame), the aligned size `Sw` and the heap's end `tw` as the code reads them. -/
structure CtxD (env : EnvH) (l : HoleList) (regs : Reg → Word) (m : MachineState) (top Sw tw : Word) : Prop where
  pre : DeallocPreC env l regs m
  win : WindowsH env top m
  stat : env.Static m
  stack : env.stackLimit.toNat + 80 ≤ top.toNat
  size : Sw.toNat = alignSize (regs .x13).toNat
  topw : tw.toNat = l.top

/-- **A callee that ends the run**: from any state, it never returns and stops only with `a0 = 2` (the panic
handler's `halt(ABORT)`). -/
def AbortsH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) (fun _ _ _ _ => False) (fun _ _ _ => False) (fun _ _ r' _ => r' .x10 = 2)

/-- **The merge loop's ghost state** with `k` iterations left and the cursor at `cur`: the holes `pre` before it
chained from `self`'s `next` word to the cell `e`, the cursor `h` and the holes after it from `e`, their shape, the
model's result `pre ++ mergeNext top k h after`, the holes from the cursor on in the write set, and the memory so
far within the write set, the static data and the code kept. -/
def MGhost (env : EnvH) (l : HoleList) (regs : Reg → Word) (m M : MachineState) (k cur : Nat) : Prop :=
  ∃ pre h after e, h.addr = cur ∧ Seg (memNat M) ((regs .x10).toNat + 8) pre e ∧
    HolesAt (memNat M) 0 8 e (h :: after) ∧ ListOk l.bottom l.top (pre ++ h :: after) ∧
    l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) =
      some ⟨pre ++ mergeNext l.top k h after, l.bottom, l.top⟩ ∧
    (∀ g ∈ h :: after, ∀ a : Word, g.Mem a.toNat → DeallocW env l regs m a) ∧
    FrameW (DeallocW env l regs m) m M ∧ env.Static M ∧ M.code = m.code

/-- **The merge loop's invariant** at its head: the registers the code keeps (the frame's stack pointer, the
alignment and the aligned size to return, the heap's end) and `x10` the iterations left. -/
def MInv (env : EnvH) (l : HoleList) (regs : Reg → Word) (m : MachineState) (ret top Sw tw : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (AbiRegs (top + 18446744073709551536#64) regs R ∧ R .x1 = ret ∧ R .x10 = BitVec.ofNat 64 k ∧ R .x11 = Sw ∧
    R .x12 = regs .x12 ∧ R .x13 = tw) ∧ 0 < k ∧ k ≤ 2 ∧ MGhost env l regs m M k (R .x14).toNat

variable {env : EnvH} {l : HoleList} {regs : Reg → Word} {m : MachineState} {top Sw tw : Word}

/-- The entry's facts as numbers, for `omega`. -/
theorem CtxD.nums (h : CtxD env l regs m top Sw tw) :
    0xa0000000 ≤ env.alloc.heap ∧ 0x10000000 ≤ l.bottom ∧ l.top ≤ 0x78000000 ∧
      env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat ∧ env.stackLimit.toNat + 80 ≤ top.toNat ∧
      top.toNat ≤ 0xc0000000 ∧ l.top ≤ env.staticLo.toNat ∧ env.staticHi.toNat ≤ env.stackLimit.toNat ∧
      (env.alloc.heap + env.alloc.statSize ≤ l.bottom ∨ l.top ≤ env.alloc.heap) ∧
      (env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap) ∧
      env.alloc.heap ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 32 ≤ env.alloc.heap + env.alloc.statSize ∧
      (regs .x10).toNat % 8 = 0 ∧ tw.toNat = l.top ∧ (regs .x12).toNat ≤ 8 := by
  obtain ⟨⟨⟨-, -, -, hb, ht, -, h7, h8, h9, -, -, -, -, h14⟩, -⟩, hw, -, hst, -, htw⟩ := h
  have hl := env.layout
  have ho := env.alloc_ok
  have hal : (regs .x12).toNat ≤ 8 := Nat.le_of_dvd (by decide) h14
  have := hw.heap_ge; have := hw.heapEnd_le
  rw [hb, ht]
  exact ⟨hw.alloc_ge, by omega, by omega, env.stat_le_stack, hst, hw.top_le, hl.1, hl.2.2, ho.2.2.1,
    ho.2.2.2.2, h7, h8, h9, by rw [htw, ht], hal⟩

/-- Reads `memNat` through stores, each address compared by `aff_omega`. -/
scoped macro "mem_rd" : tactic => `(tactic| repeat (first
  | (refine (memNat_setMem_eq ?_).trans ?_; · aff_omega)
  | (refine (memNat_setMem_ne ?_ ?_).trans ?_; · aff_omega
     · aff_omega)))

/-- `memNat` after a store, as a case on the address. -/
theorem memNat_set_if {M : MachineState} {a v : Word} {x : Nat} (hx : x < 2 ^ 64) :
    memNat (M.setMem a v) x = if x = a.toNat then v.toNat else memNat M x := by
  split
  · exact memNat_setMem_eq ‹_›
  · exact memNat_setMem_ne hx ‹_›

theorem ite_of_pos {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a := by simp [h]

theorem ite_of_neg {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- The freed block and the list's ends, as numbers. -/
theorem CtxD.ptr (hC : CtxD env l regs m top Sw tw) :
    (regs .x11).toNat % 8 = 0 ∧ l.bottom ≤ (regs .x11).toNat ∧ (regs .x11).toNat + Sw.toNat ≤ l.top ∧
      ((regs .x11).toNat = l.bottom ∨ l.bottom + 16 ≤ (regs .x11).toNat) ∧
      memNat m ((regs .x10).toNat + 16) = l.bottom ∧ memNat m ((regs .x10).toNat + 24) = l.top ∧
      Sw.toNat % 8 = 0 ∧ 16 ≤ Sw.toNat ∧ (∀ g ∈ l.holes, Disj g ⟨(regs .x11).toNat, Sw.toNat⟩) := by
  obtain ⟨⟨⟨-, hb, ht, -, -, -, -, -, -, h10, h11, h12, h13, -⟩, hC'⟩, -, -, -, hS, -⟩ := hC
  simp only [freed, Hole.stop] at h12 h13
  rw [← hS] at h12 h13
  have hSv : Sw.toNat % 8 = 0 ∧ 16 ≤ Sw.toNat := by
    rw [hS]; simp only [alignSize, alignUp, minSize]
    have := Nat.lt_div_mul_add (a := max (regs .x13).toNat 16 + 8 - 1) (b := 8) (by decide)
    exact ⟨Nat.mul_mod_left _ _, by omega⟩
  exact ⟨h10, h11, h12, hC', hb, ht, hSv.1, hSv.2, h13⟩

/-- `check_merge_bottom` keeps a node at `bottom` or at least a header above it. -/
theorem checkMergeBottom_eq {h : Hole} {bottom : Nat} (hb : h.addr = bottom ∨ bottom + 16 ≤ h.addr) :
    checkMergeBottom h bottom = h := by
  unfold checkMergeBottom minSize
  split
  · rcases hb with hb | hb
    · cases h; simp only at hb; subst hb; simp
    · omega
  · rfl

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **`deallocate`'s postcondition** at a return with the model's holes in memory. -/
theorem CtxD.post (hC : CtxD env l regs m top Sw tw) {L' : List Hole}
    (hres : l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) = some ⟨L', l.bottom, l.top⟩)
    {r' : Reg → Word} {m' : MachineState} (hab : AbiRegs top regs r') (h10 : r' .x10 = regs .x12)
    (h11 : r' .x11 = Sw) (hfr : FrameW (DeallocW env l regs m) m m') (hst : env.Static m') (hcode : m'.code = m.code)
    (hh : HolesAt (memNat m') 0 8 ((regs .x10).toNat + 8) L') :
    HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' :=
  ⟨⟨hab, hfr, hst, by unfold DeallocPost; rw [hres]; exact ⟨hh, h10, by rw [h11]; exact hC.size⟩⟩, hcode⟩

/-- **A merge's memory**: the next hole's `next` word cleared, the cursor's `size` word the sum and its `next` word
the next hole's: the headers of the merged list, within the write set. -/
theorem CtxD.merge (hC : CtxD env l regs m top Sw tw) {M : MachineState} {pre r : List Hole} {h nx : Hole} {e : Nat}
    {hw : Word} (hcur : h.addr = hw.toNat) (hseg : Seg (memNat M) ((regs .x10).toNat + 8) pre e)
    (hhol : HolesAt (memNat M) 0 8 e (h :: nx :: r)) (hok : ListOk l.bottom l.top (pre ++ h :: nx :: r))
    (hW : ∀ g ∈ h :: nx :: r, ∀ a : Word, g.Mem a.toNat → DeallocW env l regs m a)
    (hfr : FrameW (DeallocW env l regs m) m M) (hst : env.Static M) (hcode : M.code = m.code)
    (ht : h.stop = nx.addr) (hnx : (M.getMem (hw + 0x0000000000000008#64)).toNat = nx.addr) :
    let M1 := ((M.setMem (M.getMem (hw + 0x0000000000000008#64) + 0x0000000000000008#64) 0#64).setMem hw
        (M.getMem hw + M.getMem (M.getMem (hw + 0x0000000000000008#64)))).setMem (hw + 0x0000000000000008#64)
        (M.getMem (M.getMem (hw + 0x0000000000000008#64) + 0x0000000000000008#64))
    Seg (memNat M1) ((regs .x10).toNat + 8) pre e ∧
      HolesAt (memNat M1) 0 8 e (⟨h.addr, h.size + nx.size⟩ :: r) ∧ FrameW (DeallocW env l regs m) m M1 ∧
      env.Static M1 ∧ M1.code = m.code := by
  intro M1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  have hh := hok.1 h (by simp); have hn := hok.1 nx (by simp)
  simp only [Hole.stop] at hh hn ht
  have a1 : (hw + 0x0000000000000008#64).toNat = h.addr + 8 := by rw [BitVec.toNat_add]; simp; omega
  have a2 : (M.getMem (hw + 0x0000000000000008#64) + 0x0000000000000008#64).toNat = nx.addr + 8 := by
    rw [BitVec.toNat_add, hnx]; simp; omega
  have hsz1 : (M.getMem hw).toNat = h.size := by
    have := hhol.2.1; rwa [Nat.add_zero, hcur, memNat_word] at this
  have hsz2 : (M.getMem (M.getMem (hw + 0x0000000000000008#64))).toNat = nx.size := by
    have := hhol.2.2.2.1; rwa [Nat.add_zero, ← hnx, memNat_word] at this
  have hnn : memNat M (nx.addr + 8) = (M.getMem (M.getMem (hw + 0x0000000000000008#64) +
      0x0000000000000008#64)).toNat := by rw [← a2, memNat_word]
  have hB : ∀ g ∈ pre ++ h :: nx :: r, g.stop ≤ 2 ^ 64 := fun g hg => by have := (hok.1 g hg).2.2.2; omega
  have hf : ∀ g ∈ pre ++ h :: nx :: r, ¬ g.Mem ((regs .x10).toNat + 8) := fun g hg hm => by
    have := hok.1 g hg; simp only [Hole.Mem, Hole.stop] at hm this; omega
  have hmh := merge_holes (mem' := memNat M1) (fun g hg => (hok.1 g hg).2.1) hok.2 hf (by omega) hB hseg hhol
    (by simp only [Hole.stop]; omega) (fun x hb hx => by
      simp only [Hole.stop] at hx
      simp only [M1]
      rw [memNat_setMem_ne hb (by omega), memNat_setMem_ne hb (by omega), memNat_setMem_ne hb (by omega)])
    (by
      simp only [M1]
      rw [memNat_setMem_ne (by omega) (by omega), memNat_setMem_eq hcur, BitVec.toNat_add, hsz1, hsz2]
      omega)
    (by simp only [M1]; rw [memNat_setMem_eq (by omega), hnn])
  refine ⟨hmh.1, hmh.2, ?_, ?_, by simp only [M1, MachineState.code_setMem, hcode]⟩
  · have hWh := hW h (by simp); have hWn := hW nx (by simp)
    exact ((hfr.setMem (hWn _ (by rw [a2]; exact ⟨by omega, by simp only [Hole.stop]; omega⟩))).setMem
      (hWh _ (by rw [← hcur]; exact ⟨by omega, by simp only [Hole.stop]; omega⟩))).setMem
      (hWh _ (by rw [a1]; exact ⟨by omega, by simp only [Hole.stop]; omega⟩))
  · exact env.static_setMem (env.static_setMem (env.static_setMem hst (.inl (by omega))) (.inl (by omega)))
      (.inl (by omega))

set_option rv_sym.heap true in
/-- **The merge loop's body**, from its head with `MInv`, given the head with fewer iterations left. -/
theorem mergeBody (hp : p[i]? = some (tmpl L)) (hC : CtxD env l regs m top Sw tw)
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (k : Nat) (R : Reg → Word) (M : MachineState) (hI : MInv env l regs m ret top Sw tw k R M)
    (ih : ∀ k' R' M', k' < k → MInv env l regs m ret top Sw tw k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hR, hk0, hk2, pre, h, after, e, hcur, hseg, hhol, hok, hres, hW, hfr, hst, hcode⟩ := hI
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  have hh := hok.1 h (by simp)
  have hm1 : (M.getMem (R .x14)).toNat = h.size := by
    have := hhol.2.1; rwa [Nat.add_zero, hcur, memNat_word] at this
  have w1 : 0x10000000 ≤ (R .x14).toNat ∧ (R .x14).toNat + 16 ≤ 0x78000000 ∧ (R .x14).toNat % 8 = 0 := by
    simp only [Hole.stop] at hh; omega
  have hnx := holesAt_head hhol.2.2
  rw [hcur, ← toNat_add_ofNat (a := R .x14) (k := 8) (by omega), memNat_word] at hnx
  rv_introT hR
  cases after with
  | nil =>
    simp only [List.head?, Option.map_none, Option.getD_none] at hnx
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hz : M.getMem (R .x14 + 0x0000000000000008#64) = 0x0000000000000000#64 :=
      BitVec.eq_of_toNat_eq (by simpa using hnx)
    have he : (R .x14 + M.getMem (R .x14)).toNat = h.addr + h.size := by
      simp only [Hole.stop] at hh; rw [BitVec.toNat_add]; omega
    have ha : ((R .x14 + M.getMem (R .x14) + 7#64 &&& 18446744073709551608#64) + 16#64).toNat =
        alignUp (h.addr + h.size) 8 + 16 := by
      have := toNat_and_neg (R .x14 + M.getMem (R .x14) + 7#64) 8#64 (by decide)
      rw [show (0#64 - 8#64 : Word) = 18446744073709551608#64 by decide] at this
      simp only [Hole.stop] at hh
      rw [BitVec.toNat_add, this, BitVec.toNat_add, he]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, alignUp]
      omega
    have hf : ∀ g ∈ pre ++ [h], ¬ g.Mem ((regs .x10).toNat + 8) := fun g hg hm => by
      have := hok.1 g hg
      simp only [Hole.Mem, Hole.stop] at hm this; omega
    have hres' : l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) =
        some ⟨pre ++ [checkMergeTop h l.top], l.bottom, l.top⟩ := by rw [hres]; rfl
    have hok' : ∀ g ∈ pre ++ [h], 16 ≤ g.size := fun g hg => (hok.1 g hg).2.1
    have hB : ∀ g ∈ pre ++ [h], g.stop ≤ 2 ^ 64 := fun g hg => by have := (hok.1 g hg).2.2.2; omega
    rv_symT hp stop [156] through [172, 138]
    all_goals try exact absurd hz hc_1
    -- past the heap's end, or a header short of it: the hole as it is
    · exact hfr
    · exact hst
    · rw [BitVec.le_def, he, n14] at hc
      rw [hres', checkMergeTop_eq (by simp only [Hole.stop]; omega)]
      exact ⟨holesAt_append hseg hhol, rfl, hC.size⟩
    · exact hfr
    · exact hst
    · rw [BitVec.le_def, ha, n14] at hc
      rw [hres', checkMergeTop_eq (by simp only [Hole.stop]; omega)]
      exact ⟨holesAt_append hseg hhol, rfl, hC.size⟩
    -- grown to the heap's end
    · exact noCodeH hC.win hcode (inWindow_iff.2 (by omega))
    · show FrameW _ m _
      exact hfr.setMem (hW h (by simp) _ ⟨by omega, by simp only [Hole.stop] at hh ⊢; omega⟩)
    · exact env.static_setMem hst (.inl (by simp only [Hole.stop] at hh; omega))
    · rw [BitVec.lt_def, he, n14] at hc_2
      rw [BitVec.lt_def, ha, n14] at hc
      rw [hres', checkMergeTop_grow (by simp only [Hole.stop]; omega) (by simp only [Hole.stop]; omega)]
      have hg := grow_holes
        (mem' := memNat (M.setMem (R .x14) (M.getMem (R .x14) + tw - (R .x14 + M.getMem (R .x14)))))
        hok' hok.2 hf (by omega) hB hseg hhol (fun x hb hx => memNat_setMem_ne hb (by omega))
        (s := h.size + (l.top - h.stop)) (by
          rw [hcur, memNat_setMem_eq rfl, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, n14, hm1]
          simp only [Hole.stop] at hh hc_2 ⊢
          omega)
      exact ⟨holesAt_append hg.1 hg.2, rfl, hC.size⟩
  | cons nx r =>
    simp only [List.head?, Option.map_some, Option.getD_some] at hnx
    have hn := hok.1 nx (by simp)
    have hnz : ¬ M.getMem (R .x14 + 0x0000000000000008#64) = 0x0000000000000000#64 := fun h0 => by
      rw [show (0x0000000000000008#64 : Word) = BitVec.ofNat 64 8 from rfl, h0] at hnx
      simp only [Hole.stop] at hn; simp at hnx; omega
    have w2 : 0x10000000 ≤ (M.getMem (R .x14 + 0x0000000000000008#64)).toNat ∧
        (M.getMem (R .x14 + 0x0000000000000008#64)).toNat + 16 ≤ 0x78000000 ∧
        (M.getMem (R .x14 + 0x0000000000000008#64)).toNat % 8 = 0 := by
      have : (M.getMem (R .x14 + 0x0000000000000008#64)).toNat = nx.addr := hnx
      simp only [Hole.stop] at hn; omega
    have hnx' : (M.getMem (R .x14 + 0x0000000000000008#64)).toNat = nx.addr := hnx
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hdec : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k' := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp; omega
    have he : (R .x14 + M.getMem (R .x14)).toNat = h.addr + h.size := by
      simp only [Hole.stop] at hh; rw [BitVec.toNat_add]; omega
    have hT : R .x14 + M.getMem (R .x14) = M.getMem (R .x14 + 0x0000000000000008#64) ↔ h.stop = nx.addr := by
      rw [← BitVec.toNat_inj, he, hnx', Hole.stop]
    have hres1 : h.stop = nx.addr → l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) =
        some ⟨pre ++ mergeNext l.top k' ⟨h.addr, h.size + nx.size⟩ r, l.bottom, l.top⟩ := fun ht => by
      rw [hres]; simp [mergeNext, ht]
    have hres2 : ¬ h.stop = nx.addr → l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) =
        some ⟨(pre ++ [h]) ++ mergeNext l.top k' nx r, l.bottom, l.top⟩ := fun ht => by
      rw [hres]; simp [mergeNext, ht]
    have hk0 : BitVec.ofNat 64 (k' + 1) + 0xffffffffffffffff#64 = 0#64 → k' = 0 := fun h0 => by
      rw [hdec] at h0; have := congrArg BitVec.toNat h0; simp at this; omega
    have hWm : h.stop = nx.addr → ∀ g ∈ (⟨h.addr, h.size + nx.size⟩ : Hole) :: r, ∀ a : Word, g.Mem a.toNat →
        DeallocW env l regs m a := fun ht g hg a ha => by
      rcases List.mem_cons.1 hg with rfl | hg
      · by_cases hx : a.toNat < h.stop
        · exact hW h (by simp) a ⟨ha.1, hx⟩
        · refine hW nx (by simp) a ⟨?_, ?_⟩ <;> simp only [Hole.Mem, Hole.stop] at ha hx ht ⊢ <;> omega
      · exact hW g (by simp [hg]) a ha
    rv_symT hp stop [156] through [172, 138]
    all_goals try exact absurd hc_1 hnz
    -- the merge's stores
    · exact noCodeH hC.win hcode (inWindow_iff.2 (by aff_omega))
    · exact noCodeH hC.win (by simp only [MachineState.code_setMem, hcode]) (inWindow_iff.2 (by omega))
    · exact noCodeH hC.win (by simp only [MachineState.code_setMem, hcode]) (inWindow_iff.2 (by aff_omega))
    -- merged, the last iteration
    · have ht := hT.1 hc_2
      obtain rfl := hk0 hc
      have hm := hC.merge hcur hseg hhol hok hW hfr hst hcode ht hnx'
      exact hC.post (hres1 ht) (by unfold AbiRegs; and_intros <;> rfl) rfl rfl hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
        (holesAt_append hm.1 hm.2.1)
    -- merged, an iteration left
    · have ht := hT.1 hc_2
      have hm := hC.merge hcur hseg hhol hok hW hfr hst hcode ht hnx'
      have hk' : k' ≠ 0 := fun h0 => hc (by rw [hdec, h0])
      exact ih k' _ _ (by omega) ⟨⟨by unfold AbiRegs; and_intros <;> rfl, rfl, hdec, rfl, rfl, rfl⟩, by omega,
        by omega, pre, ⟨h.addr, h.size + nx.size⟩, r, e, hcur, hm.1, hm.2.1, hok.merge ht, hres1 ht, hWm ht,
        hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    -- moved, an iteration left
    · have ht : ¬ h.stop = nx.addr := fun ht => hc_2 (hT.2 ht)
      have hk' : k' ≠ 0 := fun h0 => hc (by rw [hdec, h0])
      exact ih k' _ _ (by omega) ⟨⟨by unfold AbiRegs; and_intros <;> rfl, rfl, hdec, rfl, rfl, rfl⟩, by omega,
        by omega, pre ++ [h], nx, r, h.addr + 8, hnx'.symm, seg_snoc hseg hhol.1 (by simpa using hhol.2.1),
        hhol.2.2, hok.move, hres2 ht, fun g hg => hW g (List.mem_cons_of_mem _ hg), hfr, hst, hcode⟩
    -- moved, the last iteration
    · have ht : ¬ h.stop = nx.addr := fun ht => hc_2 (hT.2 ht)
      obtain rfl := hk0 hc
      exact hC.post (hres2 ht) (by unfold AbiRegs; and_intros <;> rfl) rfl rfl hfr hst hcode
        (by simpa [mergeNext] using holesAt_append hseg hhol)

/-- **The merge loop is total**: from its head with `MInv`, the run returns with `deallocate`'s postcondition. -/
theorem mergeT (hp : p[i]? = some (tmpl L)) (hC : CtxD env l regs m top Sw tw)
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    ∀ k R M, MInv env l regs m ret top Sw tw k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (MInv env l regs m ret top Sw tw) fun k R M hI ih => mergeBody hp hC hk k R M hI ih

end Rv64mc.ProofF.Alloc.Deallocate

/-- info: 'Rv64mc.ProofF.Alloc.Deallocate.mergeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.Deallocate.mergeT
