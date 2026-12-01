/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate.Walk

  `deallocate` with the freed block at or above the first hole (`Cursor::try_insert_after` over the holes, label 45,
  program counter 90): the walk moves the cursor on while the next hole starts at or below the block (the loop at
  label 51, program counter 102, `Total.loop` with the holes after the cursor as the measure), checks the block lies
  between the cursor and the next hole (else `panic` or `panic_fmt`, excluded: the block is apart from every hole),
  links it in after the cursor (label 64, program counter 128) and runs the merge loop with two iterations from the
  cursor (`mergeT`). The walk writes only its stack frame; the memory facts it keeps are `WMem`.

  ## Main definitions

  * `WMem`, `WGhost`, `WInv`

  ## Main results

  * `WMem.init`, `WMem.stack`, `CtxD.link_ghost`: the memory facts at the walk's start, across a store into the
    frame, and the merge loop's ghost state after the link
  * `linkT`, `walkBody`, `walkT`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.Merge
import Rv64mcFaithful.ProofF.Alloc.Deallocate.WalkMem

namespace Rv64mc.ProofF.Alloc.Deallocate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.Deallocate (Link tmpl)

/-- **The memory facts the walk keeps**: the hole list in memory, the freed block's `size` word, and the memory so
far within the write set, the static data and the code kept. -/
def WMem (env : EnvH) (l : HoleList) (regs : Reg → Word) (m M : MachineState) (Sw : Word) : Prop :=
  HolesAt (memNat M) 0 8 ((regs .x10).toNat + 8) l.holes ∧ memNat M (regs .x11).toNat = Sw.toNat ∧
    FrameW (DeallocW env l regs m) m M ∧ env.Static M ∧ M.code = m.code

/-- **The walk's ghost state at the hole `c`**: the holes `pre` before it and `after` after it, `c` at or below the
block, and the model's result the walk from `c` behind `pre`. -/
def WGhost (l : HoleList) (regs : Reg → Word) (Sw : Word) (pre : List Hole) (c : Hole) (after : List Hole) : Prop :=
  l.holes = pre ++ c :: after ∧ c.addr ≤ (regs .x11).toNat ∧
    l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) =
      (insertWalk l.top ⟨(regs .x11).toNat, Sw.toNat⟩ c after).map fun hs => ⟨pre ++ hs, l.bottom, l.top⟩

/-- **The walk loop's invariant** at its head with `k` holes after the one `x16` points at: the registers the code
keeps, the ghost state at that hole, and the memory facts. -/
def WInv (env : EnvH) (l : HoleList) (regs : Reg → Word) (m : MachineState) (ret top Sw tw : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (AbiRegs (top + 18446744073709551536#64) regs R ∧ R .x1 = ret ∧ R .x11 = Sw ∧ R .x12 = regs .x12 ∧
    R .x13 = tw ∧ R .x14 = regs .x11) ∧
    (∃ pre c after, WGhost l regs Sw pre c after ∧ (R .x16).toNat = c.addr ∧ after.length = k) ∧
    WMem env l regs m M Sw

variable {env : EnvH} {l : HoleList} {regs : Reg → Word} {m : MachineState} {top Sw tw : Word}

/-- **The walk's start**: the freed block's header written, the hole list untouched. -/
theorem CtxD.wmem_init (hC : CtxD env l regs m top Sw tw) :
    WMem env l regs m ((m.setMem (regs .x11) Sw).setMem (regs .x11 + 0x0000000000000008#64) 0x0000000000000000#64)
      Sw := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, p4, p5, -, p7, p8, p9⟩ := hC.ptr
  have hok := hC.pre.1.2.2.2.2.2.1
  have a8 : (regs .x11 + 0x0000000000000008#64).toNat = (regs .x11).toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  have hW : ∀ a : Word, (regs .x11).toNat ≤ a.toNat → a.toNat < (regs .x11).toNat + Sw.toNat →
      DeallocW env l regs m a := fun a h1 h2 => .inr (.inr (.inr (.inl ⟨h1, by
        simp only [freed, Hole.stop]; rw [← hC.size]; omega⟩)))
  refine ⟨holesAt_frame (fun g hg => (hok.1 g hg).2.1) hC.pre.1.1 fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hx' : x < l.top ∧ (x < (regs .x11).toNat ∨ (regs .x11).toNat + Sw.toNat ≤ x) ∨ x = (regs .x10).toNat + 8 := by
      rcases hx with rfl | ⟨g, hg, hm⟩
      · exact .inr rfl
      · have h1 := hok.1 g hg; have h2 := p9 g hg
        simp only [Disj, Hole.Mem, Hole.stop] at hm h1 h2 ⊢
        omega
    rw [memNat_setMem_ne (by omega) (by omega), memNat_setMem_ne (by omega) (by omega)]
  · rw [memNat_setMem_ne (by omega) (by omega), memNat_setMem_eq rfl]
  · exact (FrameW.setMem (fun _ _ => rfl) (hW _ (by omega) (by omega))).setMem (hW _ (by omega) (by omega))
  · exact env.static_setMem (env.static_setMem hC.stat (.inl (by omega))) (.inl (by omega))
  · simp only [MachineState.code_setMem]

/-- **A store into the stack frame** keeps the memory facts. -/
theorem CtxD.wmem_stack (hC : CtxD env l regs m top Sw tw) (hsp : regs .x2 = top) {M : MachineState}
    (hM : WMem env l regs m M Sw) {a v : Word} (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat < top.toNat) :
    WMem env l regs m (M.setMem a v) Sw := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, -⟩ := hC.ptr
  have hok := hC.pre.1.2.2.2.2.2.1
  refine ⟨holesAt_frame (fun g hg => (hok.1 g hg).2.1) hM.1 fun x hx => ?_, ?_,
    hM.2.2.1.setMem (.inl ⟨hlo, by rw [hsp]; exact hhi⟩), env.static_setMem_stack hM.2.2.2.1 hlo,
    by simp only [MachineState.code_setMem, hM.2.2.2.2]⟩
  · have : x < env.stackLimit.toNat := by
      rcases hx with rfl | ⟨g, hg, hm⟩
      · omega
      · have := hok.1 g hg; simp only [Hole.Mem, Hole.stop] at hm this; omega
    exact memNat_setMem_ne (by omega) (by omega)
  · rw [memNat_setMem_ne (by omega) (by omega)]; exact hM.2.1

/-- **The merge loop's ghost state after the link**: the cursor's `next` word the block's address, the block's
`next` word the next hole's (or 0), with two iterations from the cursor. -/
theorem CtxD.link_ghost (hC : CtxD env l regs m top Sw tw) {pre after : List Hole} {c : Hole}
    (hg : WGhost l regs Sw pre c after) (hnx : ∀ nx r, after = nx :: r → (regs .x11).toNat < nx.addr)
    {M : MachineState} (hM : WMem env l regs m M Sw) {a v : Word} (ha : a.toNat = c.addr + 8)
    (hv : v.toNat = (after.head?.map Hole.addr).getD 0) :
    MGhost env l regs m ((M.setMem a (regs .x11)).setMem (regs .x11 + 0x0000000000000008#64) v) 2 c.addr := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, p4, p5, -, p7, p8, p9⟩ := hC.ptr
  obtain ⟨hl, hca, hres⟩ := hg
  have hok := hC.pre.1.2.2.2.2.2.1
  rw [hl] at hok p9
  have hlo : ListOk l.bottom l.top (pre ++ c :: after) :=
    ⟨fun g hg => ⟨(hok.1 g hg).1, (hok.1 g hg).2.1, (hok.1 g hg).2.2.2.1, (hok.1 g hg).2.2.2.2⟩, hok.2⟩
  have hcs : c.stop ≤ (regs .x11).toNat := by
    have := p9 c (by simp); simp only [Disj, Hole.stop] at this ⊢; omega
  have hcB := hok.1 c (by simp)
  simp only [Hole.stop] at hcB
  have hlo' := hlo.insert (nd := ⟨(regs .x11).toNat, Sw.toNat⟩) ⟨p1, p8, p2, p3⟩ p9
  have a8 : (regs .x11 + 0x0000000000000008#64).toNat = (regs .x11).toNat + 8 := by
    rw [BitVec.toNat_add]; simp; omega
  have hh := hM.1
  rw [hl] at hh
  obtain ⟨e, hseg, hcur⟩ := holesAt_split hh
  have hnext := holesAt_head hcur.2.2
  have hlk := link_holes (mem' := memNat ((M.setMem a (regs .x11)).setMem (regs .x11 + 0x0000000000000008#64) v))
    (fun g hg => (hlo'.1 g hg).2.1) hlo'.2 (fun g hg hm => by
      have := (hlo'.1 g hg).2.2.2; simp only [Hole.Mem, Hole.stop] at hm this; omega) (by omega)
    (fun g hg => by have := (hlo'.1 g hg).2.2.2; omega) hseg hcur hM.2.1
    (fun x hb h1 h2 => by dsimp only at h2; rw [memNat_setMem_ne hb (by omega), memNat_setMem_ne hb (by omega)])
    (by
      have := p9 c (by simp); simp only [Disj, Hole.stop] at this
      rw [memNat_setMem_ne (by omega) (by omega), memNat_setMem_eq ha.symm])
    (by rw [memNat_setMem_eq a8.symm, hv, hnext])
  have hW : ∀ a : Word, (regs .x11).toNat ≤ a.toNat → a.toNat < (regs .x11).toNat + Sw.toNat →
      DeallocW env l regs m a := fun a h1 h2 => .inr (.inr (.inr (.inl ⟨h1, by
        simp only [freed, Hole.stop]; rw [← hC.size]; omega⟩)))
  refine ⟨pre, c, ⟨(regs .x11).toNat, Sw.toNat⟩ :: after, e, rfl, hlk.1, hlk.2, hlo', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres, insertWalk_link hcs fun nx r h => ?_]
    · rfl
    · have := hnx nx r h
      have := p9 nx (by simp [h]); simp only [Disj, Hole.stop] at this ⊢; omega
  · intro g hg a' hm
    rcases List.mem_cons.1 hg with rfl | hg
    · exact .inr (.inr (.inl ⟨g, by rw [hl]; simp, hm⟩))
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hW a' hm.1 hm.2
    · exact .inr (.inr (.inl ⟨g, by rw [hl]; simp [hg], hm⟩))
  · exact (hM.2.2.1.setMem (.inr (.inr (.inl ⟨c, by rw [hl]; simp, by
      simp only [Hole.Mem, Hole.stop]; omega⟩)))).setMem (hW _ (by omega) (by omega))
  · exact env.static_setMem (env.static_setMem hM.2.2.2.1 (.inl (by omega))) (.inl (by omega))
  · simp only [MachineState.code_setMem, hM.2.2.2.2]

/-- A word `t + c` with `c` the two's complement of `k`, as a number: the literal stays out of `omega`'s and `simp`'s
reach (a `simp` with `BitVec.toNat_ofNat` on a literal near `2^64` makes a term the kernel rejects with deep
recursion). -/
theorem toNat_add_neg' {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; omega

/-- The frame's three stack words, as numbers. -/
theorem stack_words {top : Word} (h : 80 ≤ top.toNat) :
    (top + 18446744073709551536#64).toNat = top.toNat - 80 ∧ (top + 18446744073709551544#64).toNat = top.toNat - 72 ∧
      (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
  ⟨toNat_add_neg' rfl h, toNat_add_neg' rfl (by omega), toNat_add_neg' rfl (by omega)⟩

/-- The head of `HolesAt`'s next word, as a word. -/
theorem head_ne_zero {after : List Hole} {lo : Nat} (hlo : 0 < lo) (hb : ∀ g ∈ after, lo ≤ g.addr) {w : Word}
    (hw : w.toNat = (after.head?.map Hole.addr).getD 0) (hz : w = 0#64) : after = [] := by
  cases after with
  | nil => rfl
  | cons g r =>
    have := hb g (by simp)
    rw [hz] at hw; simp at hw; omega

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The link**: the block linked in after the cursor `c`, then the merge loop with two iterations from `c`. -/
theorem linkT (hp : p[i]? = some (tmpl L)) (hC : CtxD env l regs m top Sw tw)
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {pre after : List Hole} {c : Hole} (hg : WGhost l regs Sw pre c after)
    (hnx : ∀ nx r, after = nx :: r → (regs .x11).toNat < nx.addr) {M : MachineState}
    (hM : WMem env l regs m M Sw) {R : Reg → Word}
    (hR : AbiRegs (top + 18446744073709551536#64) regs R ∧ R .x1 = ret ∧ R .x11 = Sw ∧ R .x12 = regs .x12 ∧
      R .x13 = tw ∧ R .x14 = regs .x11)
    (h15 : (R .x15).toNat = c.addr) (h10 : (R .x10).toNat = (after.head?.map Hole.addr).getD 0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, -, -, -, -, p8, -⟩ := hC.ptr
  have hok := hC.pre.1.2.2.2.2.2.1
  have hcB := hok.1 c (by rw [hg.1]; simp)
  simp only [Hole.stop] at hcB
  have w1 : 0x10000000 ≤ (R .x15).toNat ∧ (R .x15).toNat + 16 ≤ 0x78000000 ∧ (R .x15).toNat % 8 = 0 := by omega
  have w2 : 0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 ≤ 0x78000000 ∧ (regs .x11).toNat % 8 = 0 := by
    omega
  have a8 : (R .x15 + 0x0000000000000008#64).toNat = c.addr + 8 := by rw [BitVec.toNat_add]; simp; omega
  have hgh := hC.link_ghost hg hnx hM a8 h10
  have hcode := hM.2.2.2.2
  rv_introT hR
  rv_symT hp stop [156]
  all_goals try exact noCodeH hC.win (by simp only [MachineState.code_setMem, hcode]) (inWindow_iff.2 (by aff_omega))
  refine mergeT hp hC hk 2 _ _ ⟨⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, le_refl _,
    ?_⟩
  show MGhost _ _ _ _ _ 2 (R .x15).toNat
  rw [h15]
  exact hgh

set_option rv_sym.heap true in
/-- **The walk loop's body**, from its head with `WInv`, given the head with fewer holes left. -/
theorem walkBody (hp : p[i]? = some (tmpl L)) (hC : CtxD env l regs m top Sw tw) (hsp : regs .x2 = top)
    (htop : top.toNat % 8 = 0)
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (k : Nat) (R : Reg → Word) (M : MachineState) (hI : WInv env l regs m ret top Sw tw k R M)
    (ih : ∀ k' R' M', k' < k → WInv env l regs m ret top Sw tw k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hR, ⟨pre, c, after, hg, h16, hlen⟩, hM⟩ := hI
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, -, -, -, -, p8, p9⟩ := hC.ptr
  have hok := hC.pre.1.2.2.2.2.2.1
  rw [hg.1] at hok p9
  have hcB := hok.1 c (by simp)
  simp only [Hole.stop] at hcB
  have hcs : c.addr + c.size ≤ (regs .x11).toNat := by
    have := p9 c (by simp); have := hg.2.1; simp only [Disj, Hole.stop] at *; omega
  have hh := hM.1
  rw [hg.1] at hh
  obtain ⟨e, hseg, hcur⟩ := holesAt_split hh
  have hnext := holesAt_head hcur.2.2
  rw [← h16, ← toNat_add_ofNat (a := R .x16) (k := 8) (by omega), memNat_word] at hnext
  have hsz : (M.getMem (R .x16)).toNat = c.size := by
    have := hcur.2.1; rwa [Nat.add_zero, ← h16, memNat_word] at this
  have w1 : 0x10000000 ≤ (R .x16).toNat ∧ (R .x16).toNat + 16 ≤ 0x78000000 ∧ (R .x16).toNat % 8 = 0 := by omega
  rv_introT hR
  obtain ⟨s0, s1, s2⟩ := stack_words (top := top) (by omega)
  have hlim := hC.win.stackLimit_ge
  have hbot : ∀ g ∈ after, l.bottom ≤ g.addr := fun g hg => (hok.1 g (by simp [hg])).2.2.2.1
  have hcode := hM.2.2.2.2
  rv_symT hp stop [102, 128, 244, 318]
  all_goals try exact noCodeH hC.win (by simp only [MachineState.code_setMem, hcode])
                    (hC.win.stack (by omega) (by omega))
  -- no hole after `c`: past it, or overlapping it
  · exfalso
    rw [BitVec.lt_def, BitVec.toNat_add, hsz] at hc
    omega
  · have hnil := head_ne_zero (by omega) hbot hnext hc_1
    exact linkT hp hC hk hg (fun nx r h => absurd (hnil.symm.trans h) (by simp))
      (hC.wmem_stack hsp (hC.wmem_stack hsp (hC.wmem_stack hsp hM (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega))
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩ h16 hnext
  -- the next hole at or below the block: on to it
  · cases after with
    | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hnext)) hc_1
    | cons nx r =>
      simp only [List.head?, Option.map_some, Option.getD_some] at hnext
      rw [BitVec.le_def, hnext] at hc
      refine ih r.length _ _ (by rw [← hlen]; simp) ⟨⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨pre ++ [c], nx, r, ⟨by rw [hg.1]; simp, hc, ?_⟩, hnext, rfl⟩,
        hC.wmem_stack hsp hM (by omega) (by omega)⟩
      rw [hg.2.2, insertWalk_next hc]
      simp [Option.map_map, Function.comp_def]
  -- the next hole above the block but overlapping it
  · exfalso
    cases after with
    | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hnext)) hc_1
    | cons nx r =>
      simp only [List.head?, Option.map_some, Option.getD_some] at hnext
      rw [BitVec.lt_def, hnext] at hc_2
      rw [BitVec.lt_def, hnext, BitVec.toNat_add] at hc
      have := p9 nx (by simp); simp only [Disj, Hole.stop] at this
      omega
  -- the next hole above the block: past `c`, or overlapping it
  · exfalso
    rw [BitVec.lt_def, BitVec.toNat_add, hsz] at hc
    omega
  · exact linkT hp hC hk hg (fun nx r h => by
        subst h; simp only [List.head?, Option.map_some, Option.getD_some] at hnext
        rw [BitVec.lt_def, hnext] at hc_2; exact hc_2)
      (hC.wmem_stack hsp (hC.wmem_stack hsp (hC.wmem_stack hsp hM (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega))
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩ h16 hnext

/-- **The walk loop is total**: from its head with `WInv`, the run returns with `deallocate`'s postcondition. -/
theorem walkLoop (hp : p[i]? = some (tmpl L)) (hC : CtxD env l regs m top Sw tw) (hsp : regs .x2 = top)
    (htop : top.toNat % 8 = 0)
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    ∀ k R M, WInv env l regs m ret top Sw tw k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (WInv env l regs m ret top Sw tw) fun k R M hI ih =>
    walkBody hp hC hsp htop hk k R M hI ih

set_option rv_sym.heap true in
/-- **The walk from the first hole `f`**, at or below the block: linked in after `f`, or the loop from the next hole.
-/
theorem walkT (hp : p[i]? = some (tmpl L)) (hC : CtxD env l regs m top Sw tw) (hsp : regs .x2 = top)
    (htop : top.toNat % 8 = 0)
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {f : Hole} {after : List Hole} (hg : WGhost l regs Sw [] f after) {M : MachineState}
    (hM : WMem env l regs m M Sw) {R : Reg → Word}
    (hR : AbiRegs (top + 18446744073709551536#64) regs R ∧ R .x1 = ret ∧ R .x11 = Sw ∧ R .x12 = regs .x12 ∧
      R .x13 = tw ∧ R .x14 = regs .x11)
    (h15 : (R .x15).toNat = f.addr) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, -, -, -, -, p8, p9⟩ := hC.ptr
  have hok := hC.pre.1.2.2.2.2.2.1
  rw [hg.1] at hok p9
  have hcB := hok.1 f (by simp)
  simp only [Hole.stop] at hcB
  have hcs : f.addr + f.size ≤ (regs .x11).toNat := by
    have := p9 f (by simp); have := hg.2.1; simp only [Disj, Hole.stop] at *; omega
  have hh := hM.1
  rw [hg.1, List.nil_append] at hh
  have hnext := holesAt_head hh.2.2
  rw [← h15, ← toNat_add_ofNat (a := R .x15) (k := 8) (by omega), memNat_word] at hnext
  have hsz : (M.getMem (R .x15)).toNat = f.size := by
    have := hh.2.1; rwa [Nat.add_zero, ← h15, memNat_word] at this
  have w1 : 0x10000000 ≤ (R .x15).toNat ∧ (R .x15).toNat + 16 ≤ 0x78000000 ∧ (R .x15).toNat % 8 = 0 := by omega
  obtain ⟨s0, s1, s2⟩ := stack_words (top := top) (by omega)
  have hlim := hC.win.stackLimit_ge
  have hbot : ∀ g ∈ after, l.bottom ≤ g.addr := fun g hg => (hok.1 g (by simp [hg])).2.2.2.1
  have hcode := hM.2.2.2.2
  rv_introT hR
  rv_symT hp stop [102, 128, 244, 318]
  all_goals try exact noCodeH hC.win (by simp only [MachineState.code_setMem, hcode])
                    (hC.win.stack (by omega) (by omega))
  -- no hole after `f`: past it, or overlapping it
  · have hnil := head_ne_zero (by omega) hbot hnext hc_1
    exact linkT hp hC hk hg (fun nx r h => absurd (hnil.symm.trans h) (by simp))
      (hC.wmem_stack hsp (hC.wmem_stack hsp (hC.wmem_stack hsp hM (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega))
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩ h15 (by rw [hnil]; rfl)
  · exfalso
    rw [BitVec.lt_def, BitVec.toNat_add, hsz] at hc
    omega
  -- the next hole at or below the block: the loop from it
  · cases after with
    | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hnext)) hc_1
    | cons nx r =>
      simp only [List.head?, Option.map_some, Option.getD_some] at hnext
      rw [BitVec.le_def, hnext] at hc
      refine walkLoop hp hC hsp htop hk r.length _ _ ⟨⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl,
        rfl⟩, ⟨[f], nx, r, ⟨by rw [hg.1]; simp, hc, ?_⟩, hnext, rfl⟩, hC.wmem_stack hsp hM (by omega) (by omega)⟩
      rw [hg.2.2, insertWalk_next hc]
      simp [Option.map_map, Function.comp_def]
  -- the next hole above the block but overlapping it
  · exfalso
    cases after with
    | nil => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hnext)) hc_1
    | cons nx r =>
      simp only [List.head?, Option.map_some, Option.getD_some] at hnext
      rw [BitVec.lt_def, hnext] at hc_2
      rw [BitVec.lt_def, hnext, BitVec.toNat_add] at hc
      have := p9 nx (by simp); simp only [Disj, Hole.stop] at this
      omega
  -- the next hole above the block: past `f`, or overlapping it
  · exfalso
    rw [BitVec.lt_def, BitVec.toNat_add, hsz] at hc
    omega
  · exact linkT hp hC hk hg (fun nx r h => by
        subst h; simp only [List.head?, Option.map_some, Option.getD_some] at hnext
        rw [BitVec.lt_def, hnext] at hc_2; exact hc_2)
      (hC.wmem_stack hsp (hC.wmem_stack hsp (hC.wmem_stack hsp hM (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega))
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩ h15 hnext

end Rv64mc.ProofF.Alloc.Deallocate
