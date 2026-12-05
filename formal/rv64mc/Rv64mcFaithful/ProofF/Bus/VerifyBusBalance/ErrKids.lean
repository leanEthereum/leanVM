/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrKids

  **A GKR layer's `Err` with children** (wave B2, part B30): from `ErrL 2482` (a later child's `next_scalars`
  failed), the children's buffers freed in a loop (one inlined `deallocate` each, skipped at capacity `0`), the
  error word stored at `sp + 0x148`, the children's `Vec` freed, to `ErrL 2603` and on to `ErrG`.

  ## Main definitions

  * `childFrom`: the children's buffers from child `j` on
  * `ownK`: the blocks the loops have left to free
  * `KL`: the loops' state
  * `elRegs`: the registers `EL` names, set on others (to free a block through `Vx.el_free`)

  ## Main results

  * `Vx.kl_init`, `Vx.k82e`: from `ErrL 2482` to `KL 0` (labels 2482 to 2491)
  * `Vx.kl_free`: `KL` after one child's free
  * `Vx.k82b`, `Vx.k82c`, `Vx.k82`: the loop from 2482 (body, latch, loop)
  * `Vx.x82`: labels 2507 to 2509
  * `Vx.ec_free`: a GKR layer's `Err` after freeing a block
  * `Vx.v88`: the children's `Vec` freed (labels 2588 to 2602), to `ErrL 2603`
  * `e2482`: from `ErrL 2482` to `ErrG`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrTail

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

/-- **The children's buffers from child `j` to `n`**, their records at `p` (capacity, pointer, length). -/
def childFrom (M : MachineState) (p : Word) (j n : Nat) : List Hole :=
  (List.range' j (n - j)).flatMap fun k =>
    eBuf (M.getMem (p + BitVec.ofNat 64 (24 * k + 8))) (M.getMem (p + BitVec.ofNat 64 (24 * k))).toNat

theorem childFrom_zero (M : MachineState) (p : Word) (n : Nat) : childFrom M p 0 n = childBufs M p n := by
  simp [childFrom, childBufs, List.range_eq_range']

theorem childFrom_succ (M : MachineState) (p : Word) {j n : Nat} (h : j < n) :
    childFrom M p j n =
      eBuf (M.getMem (p + BitVec.ofNat 64 (24 * j + 8))) (M.getMem (p + BitVec.ofNat 64 (24 * j))).toNat
      ++ childFrom M p (j + 1) n := by
  unfold childFrom
  rw [show n - j = (n - (j + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

theorem childFrom_self (M : MachineState) (p : Word) (n : Nat) : childFrom M p n n = [] := by
  simp [childFrom]

/-- The frame words `ownK` reads. -/
abbrev kList : List Nat := [0xe0, 0xa8, 0x40, 0x80, 0x120, 0xc0, 0xb0, 0xb8, 0x70]

/-- **The blocks left to free**: the children's buffers from `j` to `n` (records at `p`), the children's `Vec`
(capacity at `sp + 0x70`), the first child's tail (`layerErrRest 2603`), all read in `mR`. -/
def ownK (R0 : Reg → Word) (mR : MachineState) (p : Word) (j n : Nat) : List Hole :=
  childFrom mR p j n ++ vBuf GenF.Layouts.Vec.byteSize p (mR.getMem (spOf R0 + 0x70#64)).toNat ++
    layerErrRest 2603 (fun _ => 0#64) mR (spOf R0)

/-- **`KL`, the children's loops**: a GKR layer's `Err` with the children from `j` on, their `Vec` and the first
child's tail left to free, as `mR` names them (its frame words `kList` and the `n` records kept); `ALLOC + 8` at
`sp + 0x150`, the first child's buffer in `x14`. -/
structure KL (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb : List Hole) (w : List E) (mR : MachineState) (p : Word) (j n : Nat) :
    Prop where
  common : ErrCommon env l t live0 R0 m0 regs m bc bL
  res : regs .x25 = R0 .x10
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  x14 : regs .x14 = m.getMem (spOf R0 + 0xe0#64)
  weights : WeightsAt R0 m w wb
  fk : ∀ c ∈ kList, m.getMem (spOf R0 + BitVec.ofNat 64 c) = mR.getMem (spOf R0 + BitVec.ofNat 64 c)
  rk : ∀ d, d < 24 * n → m.getMem (p + BitVec.ofNat 64 d) = mR.getMem (p + BitVec.ofNat 64 d)
  kids : n ≤ (mR.getMem (spOf R0 + 0x70#64)).toNat
  heap : HeapAt env live0 τ0 live m (bL ++ wb ++ ownK R0 mR p j n) (vbbP l bc)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The children's `Vec` is a block in use** when a child is left, its records inside it. -/
theorem KL.vec {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat}
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P j n) (hn : 0 < n) :
    (⟨P.toNat, alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)⟩ : Hole) ∈ live := by
  have := h.kids
  refine h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
  unfold ownK
  simp only [vBuf, show (mR.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- The cursor's capacity word, eight below it. -/
theorem kcur_sub (P : Word) (j : Nat) :
    P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64 = P + BitVec.ofNat 64 (24 * j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 64 8 + 18446744073709551608#64 : Word) = 0#64 by decide, BitVec.add_zero]

/-- The cursor moved to the next record. -/
theorem kcur_next (P : Word) (j : Nat) :
    P + BitVec.ofNat 64 (24 * j + 8) + 24#64 = P + BitVec.ofNat 64 (24 * (j + 1) + 8) := by
  rw [BitVec.add_assoc, show 24 * (j + 1) + 8 = 24 * j + 8 + 24 by omega, BitVec.ofNat_add (24 * j + 8) 24]

/-- The cursor at the end exactly after the last record. -/
theorem kcur_end (P : Word) {j n : Nat} (hn : 24 * n + 8 < 2 ^ 64) (hj : j < n) :
    P + BitVec.ofNat 64 (24 * (j + 1) + 8) = P + BitVec.ofNat 64 (24 * n + 8) ↔ j + 1 = n := by
  constructor
  · intro h
    have := congrArg BitVec.toNat ((BitVec.add_right_inj P).1 h)
    have h1 : 24 * (j + 1) + 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hn
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hn] at this
    omega
  · intro h
    rw [h]

/-- **`KL` at other registers** keeping the ones it names. -/
theorem KL.rg {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat}
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P j n) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0)
    (r14 : regs' .x14 = regs .x14) (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) :
    KL env l t live0 R0 m0 τ0 live regs' m bc bL wb w mR P j n :=
  ⟨⟨{ h.common.fr with sp := r2 }, h.common.model, r26.trans h.common.alloc, h.common.layouts⟩, r25.trans h.res,
    h.alloc8, r14.trans h.x14, h.weights, h.fk, h.rk, h.kids, h.heap⟩

/-- **`layerErrRest` at 2603**, the first child's tail, read from eight frame words. -/
theorem lr2603 (r : Reg → Word) (M : MachineState) (sp : Word) :
    layerErrRest 2603 r M sp =
      eBuf (M.getMem (sp + BitVec.ofNat 64 0xe0)) (M.getMem (sp + BitVec.ofNat 64 0xa8)).toNat ++
      (vBuf GenF.Layouts.OptionE.byteSize (M.getMem (sp + BitVec.ofNat 64 0x40))
          (M.getMem (sp + BitVec.ofNat 64 0x80)).toNat ++
        eBuf (M.getMem (sp + BitVec.ofNat 64 0x120)) (M.getMem (sp + BitVec.ofNat 64 0xc0)).toNat ++
        eBuf (M.getMem (sp + BitVec.ofNat 64 0xb0)) (M.getMem (sp + BitVec.ofNat 64 0xb8)).toNat) := rfl

/-- **`layerErrRest 2603` at memories agreeing on `kList`.** -/
theorem lr2603_eq (r r' : Reg → Word) {M M' : MachineState}
    (h : ∀ c ∈ kList, M.getMem (spOf R0 + BitVec.ofNat 64 c) = M'.getMem (spOf R0 + BitVec.ofNat 64 c)) :
    layerErrRest 2603 r M (spOf R0) = layerErrRest 2603 r' M' (spOf R0) := by
  rw [lr2603, lr2603, h 0xe0 (by decide), h 0xa8 (by decide), h 0x40 (by decide), h 0x80 (by decide),
    h 0x120 (by decide), h 0xc0 (by decide), h 0xb0 (by decide), h 0xb8 (by decide)]

/-- `childBufs` at memories agreeing on the `n` records. -/
theorem childBufs_congr {M M' : MachineState} (p : Word) (n : Nat)
    (h : ∀ d, d < 24 * n → M.getMem (p + BitVec.ofNat 64 d) = M'.getMem (p + BitVec.ofNat 64 d)) :
    childBufs M p n = childBufs M' p n := by
  unfold childBufs
  refine List.flatMap_congr fun k hk => ?_
  have := List.mem_range.1 hk
  rw [h (24 * k + 8) (by omega), h (24 * k) (by omega)]

/-- **`layerErrRest` at 2482**: the children's buffers, their `Vec`, the first child's tail. -/
theorem lr2482 (r : Reg → Word) (M : MachineState) (sp : Word) :
    layerErrRest 2482 r M sp = childBufs M (M.getMem (sp + 0x148#64)) ((r .x18).toNat + 1) ++
      vBuf GenF.Layouts.Vec.byteSize (M.getMem (sp + 0x148#64)) (r .x11).toNat ++
      layerErrRest 2603 (fun _ => 0#64) M sp := rfl

/-- **`layerErrRest` at 2603 across a store at `sp + 0x70`**, a word it does not read. -/
theorem lr2603_set70 (r : Reg → Word) (M : MachineState) (sp v : Word) :
    layerErrRest 2603 r (M.setMem (sp + 0x70#64) v) sp = layerErrRest 2603 r M sp := by
  have ne : ∀ a : Word, a ≠ 0x70#64 → sp + a ≠ sp + 0x70#64 := fun a ha e => ha ((BitVec.add_right_inj sp).1 e)
  rw [lr2603, lr2603, MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0xe0) (by decide)),
    MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0xa8) (by decide)),
    MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0x40) (by decide)),
    MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0x80) (by decide)),
    MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0x120) (by decide)),
    MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0xc0) (by decide)),
    MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0xb0) (by decide)),
    MachineState.getMem_setMem_ne (ne (BitVec.ofNat 64 0xb8) (by decide))]

/-- The entry's end cursor, after the last of `x + 1` records. -/
theorem kend (P x : Word) :
    (x <<< 4) + (x <<< 3) + P + 32#64 = P + BitVec.ofNat 64 (24 * (x.toNat + 1) + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.reducePow]
  omega


/-- The registers `EL` names, set on `r`: `ALLOC + 8` in `x8`, `0` in `x9` and `x16`. -/
def elRegs (env : EnvH) (r : Reg → Word) : Reg → Word :=
  Function.update (Function.update (Function.update r .x8 (allocW env + 8#64)) .x9 0#64) .x16 0#64

/-- **`EL` from its parts**, at `elRegs`. -/
theorem el_of {bL wb own : List Hole} {w : List E} (hc : ErrCommon env l t live0 R0 m0 regs m bc bL)
    (hres : regs .x25 = R0 .x10) (h8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64)
    (hw : WeightsAt R0 m w wb) (hh : HeapAt env live0 τ0 live m (bL ++ wb ++ own) (vbbP l bc)) :
    EL env l t live0 R0 m0 τ0 live (elRegs env regs) m bc bL wb w own :=
  ⟨⟨{ hc.fr with sp := by simpa [elRegs, Function.update] using hc.fr.sp }, hc.model,
    by simpa [elRegs, Function.update] using hc.alloc, hc.layouts⟩, by simpa [elRegs, Function.update] using hres,
    by simp [elRegs, Function.update], h8, by simp [elRegs, Function.update, errVariants],
    by simp [elRegs, Function.update], hw, hh⟩

/-- **`EL`'s parts**, at any registers keeping `x2` and `x26`. -/
theorem EL.parts {bL wb own : List Hole} {w : List E} {r : Reg → Word}
    (h : EL env l t live0 R0 m0 τ0 live (elRegs env r) m bc bL wb w own) :
    ErrCommon env l t live0 R0 m0 r m bc bL ∧ r .x25 = R0 .x10 ∧
      m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64 ∧
      WeightsAt R0 m w wb ∧ HeapAt env live0 τ0 live m (bL ++ wb ++ own) (vbbP l bc) :=
  ⟨⟨{ h.common.fr with sp := by simpa [elRegs, Function.update] using h.common.fr.sp }, h.common.model,
    by simpa [elRegs, Function.update] using h.common.alloc, h.common.layouts⟩,
    by simpa [elRegs, Function.update] using h.res, h.alloc8, h.weights, h.heap⟩

/-- **`ErrL 2603` from `KL n`** with no children's `Vec` left (capacity `0` or freed). -/
theorem KL.toL {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {n : Nat}
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P n n) (hz : (mR.getMem (spOf R0 + 0x70#64)).toNat = 0)
    (hwd : (m.getMem (spOf R0 + 0x148#64)).toNat < errVariants) :
    ErrL env l t live0 R0 m0 τ0 live regs m bc 2603 bL wb w := by
  refine ⟨h.common, h.res, h.alloc8, fun _ => h.x14, fun e => absurd e (by decide),
    ⟨fun e => absurd e (by decide), fun _ => hwd⟩, h.weights, ?_, ⟨fun e => absurd e (by decide),
    fun e => absurd e (by decide)⟩⟩
  have e := h.heap
  rw [ownK, childFrom_self] at e
  simp only [vBuf, hz, ↓reduceIte, List.nil_append] at e
  rwa [lr2603_eq (fun _ => 0#64) regs (fun c hc => (h.fk c hc).symm)] at e

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- A record word of a block in use is not a frame word. -/
theorem rec_ne {g : Rv64mc.Heap.Llff.LHeap} {M : MachineState} (hA : AllocAt env.alloc M g live) {B : Hole}
    (hB : B ∈ live) {P : Word} (hP : P.toNat = B.addr) {d c : Nat} (hd : d < B.size) (hc : c < 0x5d0) :
    P + BitVec.ofNat 64 d ≠ spOf R0 + BitVec.ofNat 64 c := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  obtain ⟨v1, v2, -⟩ := allocAt_block hA hB
  refine Tactic.ne_of_toNat ?_
  rw [V.frame_toNat hc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`KL 0`, from `ErrL 2482`** after the store at label 2482 of the children's capacity at `sp + 0x70`. -/
theorem kl_init {bL wb : List Hole} {w : List E} (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2482 bL wb w) :
    KL env l t live0 R0 m0 τ0 live regs (m.setMem (spOf R0 + 0x70#64) (regs .x11)) bc bL wb w
      (m.setMem (spOf R0 + 0x70#64) (regs .x11)) (m.getMem (spOf R0 + 0x148#64)) 0 ((regs .x18).toNat + 1) ∧
      24 * ((regs .x18).toNat + 1) + 8 < 2 ^ 64 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have e70 := V.frame_toNat (R0 := R0) (c := 0x70) (by decide)
  have hkid := h.kids.1 rfl
  set P := m.getMem (spOf R0 + 0x148#64) with hP
  set n := (regs .x18).toNat + 1 with hn
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hVB : (⟨P.toNat, alignSize (GenF.Layouts.Vec.byteSize * (regs .x11).toNat)⟩ : Hole) ∈ live := by
    refine h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
    rw [lr2482]
    simp only [vBuf, show (regs .x11).toNat ≠ 0 by omega, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (regs .x11).toNat)
  obtain ⟨v1, v2, -⟩ := allocAt_block hA hVB
  simp only [GenF.Layouts.Vec.byteSize] at hal v2
  dsimp only at v1 v2
  have hrk : ∀ d, d < 24 * n → (m.setMem (spOf R0 + 0x70#64) (regs .x11)).getMem (P + BitVec.ofNat 64 d) =
      m.getMem (P + BitVec.ofNat 64 d) := fun d hd =>
    MachineState.getMem_setMem_ne (V.rec_ne hA hVB rfl (d := d) (c := 0x70)
      (by dsimp only; simp only [GenF.Layouts.Vec.byteSize]; omega) (by decide))
  have hLa := V.layouts_store (c := 0x70) (Or.inl (by decide)) (regs .x11) h.heap
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) h.common.layouts
  obtain ⟨-, hWt⟩ := V.lw_keep (M := m) (M' := m.setMem (spOf R0 + 0x70#64) (regs .x11))
    (fun x h1 _ => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e70]; omega)))
    (fun b hb x h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      obtain ⟨-, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _
        (List.mem_append_left _ hb)))
      rw [e70]; omega))) h.common.layouts h.weights
  have kf : ∀ c, c < 0x5d0 → c ≠ 0x70 → (m.setMem (spOf R0 + 0x70#64) (regs .x11)).getMem
      (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hne =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e70, V.frame_toNat hc]; omega))
  have k148 := kf 0x148 (by decide) (by decide)
  have hown : layerErrRest 2482 regs m (spOf R0) =
      ownK R0 (m.setMem (spOf R0 + 0x70#64) (regs .x11)) P 0 n := by
    rw [lr2482, ownK, childFrom_zero, MachineState.getMem_setMem_eq, lr2603_set70, ← hP, ← hn,
      childBufs_congr P n hrk]
  refine ⟨⟨⟨V.frE_store (c := 0x70) (by decide) _ h.common.fr h.common.fr.sp, h.common.model, h.common.alloc,
    hLa⟩,
    h.res, (kf 0x150 (by decide) (by decide)).trans h.alloc8,
    (h.x14 (Or.inr rfl)).trans (kf 0xe0 (by decide) (by decide)).symm, hWt, fun _ _ => rfl, fun _ _ => rfl,
    by rw [MachineState.getMem_setMem_eq]; omega, ?_⟩, by omega⟩
  rw [← hown]
  exact V.heap_store (c := 0x70) (by decide) _ h.heap


/-- **`KL` after child `j`'s free** (an inlined `deallocate`), at registers keeping the ones it names. -/
theorem kl_free {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} {M : MachineState}
    (h : KL env l t live0 R0 m0 τ0 live regs M bc bL wb w mR P j n) (hj : j < n)
    (hB : eBuf (mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat =
      [⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
        alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩])
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc) {l' : HoleList}
    (hdl : g.list.deallocate (mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat
      (alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)) = some l')
    {M1 : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase ⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
      alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩) sp') M M1)
    (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M1.setMem A v)
      ⟨l', g.used - alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩
      (live.erase ⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
        alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) (hx25 : regs' .x25 = regs .x25)
    (hx14 : regs' .x14 = M1.getMem (spOf R0 + 0xe0#64)) :
    KL env l t live0 R0 m0 τ0 (live.erase ⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
        alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩) regs' (M1.setMem A v) bc bL wb w mR P
      (j + 1) n ∧
      ∀ c, c < 0x5d0 → (M1.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) =
        M.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  set B : Hole := ⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
    alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩ with hBdef
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hown : ownK R0 mR P j n = B :: ownK R0 mR P (j + 1) n := by
    simp only [ownK, childFrom_succ mR P hj, hB, List.cons_append, List.nil_append, List.append_assoc]
  have hheap0 := h.heap
  rw [hown] at hheap0
  have hheap := hheap0.perm_own (List.perm_middle (l₁ := bL ++ wb) (a := B) (l₂ := ownK R0 mR P (j + 1) n))
  have hb : B ∈ live := hheap.perm.symm.subset (List.mem_cons_self ..)
  have hp' : (live.erase B).Perm (bL ++ wb ++ ownK R0 mR P (j + 1) n ++ live0) := by
    have e := hheap.perm.erase B
    simpa only [List.cons_append, List.erase_cons_head] using e
  have hl : ∀ c ∈ live0, c ∈ live.erase B := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase B) sp') M (M1.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hs := V.sp_toNat
  have hlim := V.lim
  have htop := top.isLt
  have hkeep : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → (M1.setMem A v).getMem x = M.getMem x := fun x hx =>
    hfA x (notStep_frame (by omega) hsp hx)
  have kc : ∀ c, c < 0x5d0 → (M1.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) =
      M.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc => hkeep _ (by rw [V.frame_toNat hc]; omega)
  obtain ⟨hLa, hWt⟩ := V.lw_keep (M' := M1.setMem A v) (fun x h1 _ => hkeep x (by omega))
    (fun c hc x h1 h2 => hfA x (notStep_block hA'.get (hp'.symm.subset (List.mem_append_left _
      (List.mem_append_left _ hc))) h1 h2)) h.common.layouts h.weights
  have hrk : ∀ d, d < 24 * n → (M1.setMem A v).getMem (P + BitVec.ofNat 64 d) =
      mR.getMem (P + BitVec.ofNat 64 d) := by
    intro d hd
    have hn : 0 < n := by omega
    have hvb := h.vec hn
    have hvb' : (⟨P.toNat, alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)⟩ :
        Hole) ∈
        live.erase B := by
      refine hp'.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
      have := h.kids
      unfold ownK
      simp only [vBuf, show (mR.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨v1, v2, -⟩ := allocAt_block hA hvb
    have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)
    have hk := h.kids
    simp only [GenF.Layouts.Vec.byteSize] at hal v2
    dsimp only at v1 v2
    have ad : (P + BitVec.ofNat 64 d).toNat = P.toNat + d := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hfA _ (notStep_block hA'.get hvb' (by dsimp only; omega)
      (by dsimp only; simp only [GenF.Layouts.Vec.byteSize]; omega))]
    exact h.rk d hd
  refine ⟨⟨⟨V.frE_step h.common.fr hfA hl hsp hx2, h.common.model, hx26, hLa⟩, hx25.trans h.res,
    (kc 0x150 (by decide)).trans h.alloc8,
    hx14.trans ((hf _ (notStep_frame (by omega) hsp (by rw [V.frame_toNat (by decide)]; omega))).trans
      (kc 0xe0 (by decide)).symm), hWt, fun c hc => (kc c ?_).trans (h.fk c hc), hrk, h.kids,
    HeapAt.free hheap rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩⟩, kc⟩
  simp only [kList, List.mem_cons, List.not_mem_nil, or_false] at hc
  omega

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **The loop from 2482, its body** (labels 2494 to 2506): child `j`'s buffer freed (skipped at capacity `0`), to
2492 with `KL (j + 1)`. -/
theorem k82b {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} (hj : j < n)
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P j n)
    (hr : regs .x8 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x20 = allocW env + 8#64)
    (hk : ∀ live' regs' m', KL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w mR P (j + 1) n →
      regs' .x8 = regs .x8 ∧ regs' .x18 = regs .x18 ∧ regs' .x19 = regs .x19 ∧ regs' .x20 = regs .x20 ∧
      m'.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) → Run p i Q ret top rest m0 4984 regs' m') :
    Run p i Q ret top rest m0 4988 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ge0 := hdr_win V (nD := 0) (c := 0xe0) V.need hw (by decide) (by decide)
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hVBl := h.vec (by omega)
  obtain ⟨v1, v2, v3⟩ := allocAt_block hA hVBl
  have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)
  have hkn := h.kids
  simp only [GenF.Layouts.Vec.byteSize] at hal v2
  dsimp only at v1 v2 v3
  have ad : ∀ d, d < 24 * n → (P + BitVec.ofNat 64 d).toNat = P.toNat + d := fun d hd => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have kcap : m.getMem (P + BitVec.ofNat 64 (24 * j)) = mR.getMem (P + BitVec.ofNat 64 (24 * j)) :=
    h.rk _ (by omega)
  have kptr : m.getMem (P + BitVec.ofNat 64 (24 * j + 8)) = mR.getMem (P + BitVec.ofNat 64 (24 * j + 8)) :=
    h.rk _ (by omega)
  have eC : (P + BitVec.ofNat 64 (24 * j)).toNat = P.toNat + 24 * j := ad _ (by omega)
  have eP : (P + BitVec.ofNat 64 (24 * j + 8)).toNat = P.toNat + 24 * j + 8 := ad _ (by omega)
  have wC : inWindow (P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64) 8 = true := by
    rw [kcur_sub]; exact hw.heap (by omega) (by rw [eC]; omega)
  have aC : (P + BitVec.ofNat 64 (24 * j + 8) + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [kcur_sub, eC]; omega
  have wP : inWindow (P + BitVec.ofNat 64 (24 * j + 8)) 8 = true := hw.heap (by omega) (by rw [eP]; omega)
  have aP : (P + BitVec.ofNat 64 (24 * j + 8)).toNat % 8 = 0 := by rw [eP]; omega
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧
      regs .x8 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x20 = 0xa0002010#64 :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, hr.1, by rw [hr.2, hAW]; rfl⟩
  have h26 : (0xa0002008#64 : Word) = regs .x26 := (h.common.alloc.trans hAW).symm
  have h20 : (0xa0002010#64 : Word) = regs .x20 := by rw [hr.2, hAW]; rfl
  by_cases hz : mR.getMem (P + BitVec.ofNat 64 (24 * j)) = 0#64
  · have e0 : eBuf (mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat =
        [] := by simp [vBuf, hz]
    have h' : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P (j + 1) n := by
      refine ⟨h.common, h.res, h.alloc8, h.x14, h.weights, h.fk, h.rk, h.kids, ?_⟩
      have e := h.heap
      rwa [ownK, childFrom_succ mR P hj, e0, List.nil_append] at e
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [4984] with [hL]
    all_goals subst hP
    all_goals simp only [kcur_sub, kcap, kptr] at *
    all_goals first
      | exact absurd hz (by assumption)
      | exact hk _ _ _ (h'.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..)
          (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans h26))
          ⟨(Tactic.rf_get_x8 ..).trans hr.1.symm, Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
            (Tactic.rf_get_x20 ..).trans h20, rfl⟩ hcd
  · have hcap0 : (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat ≠ 0 := fun e =>
      hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eB : eBuf (mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))) (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat =
        [⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
          alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩] := by simp [vBuf, hcap0]
    have hb : (⟨(mR.getMem (P + BitVec.ofNat 64 (24 * j + 8))).toNat,
        alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)⟩ : Hole) ∈ live := by
      refine h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ ?_))
      rw [ownK, childFrom_succ mR P hj, eB]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : (mR.getMem (P + BitVec.ofNat 64 (24 * j)) <<< 4).toNat =
        16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (mR.getMem (P + BitVec.ofNat 64 (24 * j))).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [4984] with [hL, hnD] using [hgD]
    all_goals subst hP
    all_goals simp only [kcur_sub, kcap, kptr, ee0] at *
    all_goals try rw [← V.sp_eq] at hret1_14
    all_goals try first
      | exact absurd (by assumption) hz
      | (have hstk := V.stk; rw [toNat_neg (k := 1488) rfl (by omega)]; omega)
      | exact V.static h.common.fr.frame
      | exact AllocAtS.intro hA
      | (show alignSize (mR.getMem (P + BitVec.ofNat 64 (24 * j)) <<< 4).toNat = _; rw [hsh])
    obtain ⟨hK, kc⟩ := V.kl_free h hj eB hA hτg hτ hd hret1_14 (Nat.le_refl _) hAW.symm hret1_18
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) ((Tactic.rf_get_x26 ..).trans hAW.symm)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x14 ..)
    refine hk _ _ _ hK ⟨(Tactic.rf_get_x8 ..).trans hr.1.symm, Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
      (Tactic.rf_get_x20 ..).trans h20, kc 0x148 (by decide)⟩ ?_
    simp only [MachineState.code_setMem]; rw [hret1_19]; exact hcd

/-- **`KL` across the store at `sp + 0x148`** (label 2508). -/
theorem kl_store {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} {M : MachineState}
    (h : KL env l t live0 R0 m0 τ0 live regs M bc bL wb w mR P j n) (v : Word) :
    KL env l t live0 R0 m0 τ0 live regs (M.setMem (spOf R0 + 0x148#64) v) bc bL wb w mR P j n := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have e148 := V.frame_toNat (R0 := R0) (c := 0x148) (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hLa := V.layouts_store (c := 0x148) (Or.inl (by decide)) v h.heap
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) h.common.layouts
  obtain ⟨-, hWt⟩ := V.lw_keep (M := M) (M' := M.setMem (spOf R0 + 0x148#64) v)
    (fun x h1 _ => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e148]; omega)))
    (fun b hb x h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      obtain ⟨-, c2, -⟩ := allocAt_block hA (h.heap.perm.symm.subset (List.mem_append_left _
        (List.mem_append_left _ hb)))
      rw [e148]; omega))) h.common.layouts h.weights
  have kf : ∀ c, c < 0x5d0 → c ≠ 0x148 →
      (M.setMem (spOf R0 + 0x148#64) v).getMem (spOf R0 + BitVec.ofNat 64 c) =
      M.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hne =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e148, V.frame_toNat hc]; omega))
  refine ⟨⟨V.frE_store (c := 0x148) (by decide) v h.common.fr h.common.fr.sp, h.common.model, h.common.alloc,
    hLa⟩,
    h.res, (kf 0x150 (by decide) (by decide)).trans h.alloc8, h.x14.trans (kf 0xe0 (by decide) (by decide)).symm,
    hWt, fun c hc => (kf c ?_ ?_).trans (h.fk c hc), fun d hd => ?_, h.kids,
    V.heap_store (c := 0x148) (by decide) v h.heap⟩
  · simp only [kList, List.mem_cons, List.not_mem_nil, or_false] at hc; omega
  · simp only [kList, List.mem_cons, List.not_mem_nil, or_false] at hc; omega
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
    · exact h.rk d hd
    have hn : 0 < n := by omega
    obtain ⟨v1, v2, -⟩ := allocAt_block hA (h.vec hn)
    have hal := le_alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)
    have hk := h.kids
    simp only [GenF.Layouts.Vec.byteSize] at hal v2
    dsimp only at v1 v2
    rw [e148, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxRecDepth 4000 in
/-- **The loop from 2482, its latch** (labels 2492, 2493): the cursor moved to child `j + 1`, back to 2494 or, after
the last child, to 2507. -/
theorem k82c {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} (hj : j < n)
    (hn : 24 * n + 8 < 2 ^ 64) (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P (j + 1) n)
    (hr : regs .x8 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x18 = P + BitVec.ofNat 64 (24 * n + 8))
    (hk1 : ∀ regs', j + 1 < n → KL env l t live0 R0 m0 τ0 live regs' m bc bL wb w mR P (j + 1) n →
      regs' .x8 = P + BitVec.ofNat 64 (24 * (j + 1) + 8) → regs' .x18 = regs .x18 → regs' .x19 = regs .x19 →
      regs' .x20 = regs .x20 → Run p i Q ret top rest m0 4988 regs' m)
    (hk2 : ∀ regs', KL env l t live0 R0 m0 τ0 live regs' m bc bL wb w mR P n n → regs' .x19 = regs .x19 →
      Run p i Q ret top rest m0 5014 regs' m) :
    Run p i Q ret top rest m0 4984 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x8 = P + BitVec.ofNat 64 (24 * j + 8) ∧
      regs .x18 = P + BitVec.ofNat 64 (24 * n + 8) := ⟨h.common.fr.sp.trans V.sp_eq, hr.1, hr.2⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
  rv_introT hR
  rv_symTH hp stop [4988, 5014] with [hL]
  all_goals subst hP
  all_goals simp only [kcur_next, kcur_end P hn hj] at *
  all_goals first
    | exact hk1 _ (by omega) (h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x18 ..).trans hr.2.symm)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) hcd
    | exact hk2 _ (by
        obtain rfl := (by assumption : j + 1 = n)
        exact h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x25 ..)
          (Tactic.rf_get_x26 ..)) (Tactic.rf_get_x19 ..) hcd

set_option maxRecDepth 4000 in
/-- **Labels 2507 to 2509**: the children's pointer reloaded, the error word stored at `sp + 0x148`; to 2588. -/
theorem x82 {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {n : Nat}
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P n n)
    (hP : m.getMem (spOf R0 + 0x148#64) = P) (hwd : (regs .x19).toNat < errVariants)
    (hk : ∀ regs' m', KL env l t live0 R0 m0 τ0 live regs' m' bc bL wb w mR P n n → regs' .x8 = P →
      (m'.getMem (spOf R0 + 0x148#64)).toNat < errVariants → Run p i Q ret top rest m0 5176 regs' m') :
    Run p i Q ret top rest m0 5014 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have g148 := hdr_win V (nD := 0) (c := 0x148) V.need hw (by decide) (by decide)
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hR : regs .x2 = top + 18446744073709550128#64 := h.common.fr.sp.trans V.sp_eq
  generalize hP' : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
  rv_introT hR
  rv_symTH hp stop [5176] with [hL]
  subst hP'
  simp only [e148] at *
  refine hk _ _ ((V.kl_store h (regs .x19)).rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..)
    (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)) ((Tactic.rf_get_x8 ..).trans hP) ?_ hcd
  rw [MachineState.getMem_setMem_eq]; exact hwd

set_option maxRecDepth 4000 in
/-- **Labels 2482 to 2491**: the children's capacity stored at `sp + 0x70`, the cursor at the first child's pointer,
the end after the last record, `ALLOC + 8` in `x20`; to 2494 with `KL 0`. -/
theorem k82e {bL wb : List Hole} {w : List E} (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2482 bL wb w)
    (hk : ∀ regs', KL env l t live0 R0 m0 τ0 live regs' (m.setMem (spOf R0 + 0x70#64) (regs .x11)) bc bL wb w
      (m.setMem (spOf R0 + 0x70#64) (regs .x11)) (m.getMem (spOf R0 + 0x148#64)) 0 ((regs .x18).toNat + 1) →
      regs' .x8 = m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * 0 + 8) →
      regs' .x18 = m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * ((regs .x18).toNat + 1) + 8) →
      regs' .x20 = allocW env + 8#64 → regs' .x19 = regs .x19 →
      Run p i Q ret top rest m0 4988 regs' (m.setMem (spOf R0 + 0x70#64) (regs .x11))) :
    Run p i Q ret top rest m0 4964 regs m := by
  intro hcd
  obtain ⟨hK, -⟩ := V.kl_init h
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hs := V.sp_toNat
  have hlim := V.lim
  have e70 : top + 18446744073709550240#64 = spOf R0 + 0x70#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have g70 := hdr_win V (nD := 0) (c := 0x70) V.need hw (by decide) (by decide)
  have g148 := hdr_win V (nD := 0) (c := 0x148) V.need hw (by decide) (by decide)
  have g150 := hdr_win V (nD := 0) (c := 0x150) V.need hw (by decide) (by decide)
  have kf : ∀ c, c < 0x5d0 → c ≠ 0x70 → (m.setMem (spOf R0 + 0x70#64) (regs .x11)).getMem
      (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hne =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [V.frame_toNat (c := 0x70) (by decide), V.frame_toNat hc]; omega))
  have k148 := kf 0x148 (by decide) (by decide)
  have k150 := kf 0x150 (by decide) (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 := h.common.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
  rv_introT hR
  rv_symTH hp stop [4988] with [hL]
  subst hP
  simp only [e70, e148, e150] at *
  simp only [k148, k150] at *
  refine hk _ (hK.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x26 ..)) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x18 ..).trans (kend _ _))
    ((Tactic.rf_get_x20 ..).trans h.alloc8) (Tactic.rf_get_x19 ..) hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **The loop from 2482** (labels 2492 to 2506): every child's buffer from `j` on freed, to 2507 with `KL n`. -/
theorem k82 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {j n : Nat} (hj : j < n)
    (hn : 24 * n + 8 < 2 ^ 64) (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P j n)
    (hr : regs .x8 = P + BitVec.ofNat 64 (24 * j + 8) ∧ regs .x18 = P + BitVec.ofNat 64 (24 * n + 8) ∧
      regs .x20 = allocW env + 8#64)
    (hk : ∀ live' regs' m', KL env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w mR P n n →
      regs' .x19 = regs .x19 → m'.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) →
      Run p i Q ret top rest m0 5014 regs' m') :
    Run p i Q ret top rest m0 4988 regs m := by
  suffices H : ∀ k j, n - j = k → j < n → ∀ live regs' m',
      KL env l t live0 R0 m0 τ0 live regs' m' bc bL wb w mR P j n →
      regs' .x8 = P + BitVec.ofNat 64 (24 * j + 8) → regs' .x18 = regs .x18 → regs' .x19 = regs .x19 →
      regs' .x20 = regs .x20 → m'.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64) →
      Run p i Q ret top rest m0 4988 regs' m' from
    H _ j rfl hj _ _ _ h hr.1 rfl rfl rfl rfl
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hkj hj live regs' m' hc r8 r18 r19 r20 r148
    exact V.k82b hDe hnD hj hc ⟨r8, r20.trans hr.2.2⟩ fun live'' regs'' m'' h' ⟨e8, e18, e19, e20, e148⟩ =>
      V.k82c hj hn h' ⟨e8.trans r8, e18.trans (r18.trans hr.2.1)⟩
        (fun regs3 hlt h3 s8 s18 s19 s20 => ih (j + 1) (by omega) hlt _ _ _ h3 s8 (s18.trans (e18.trans r18))
          (s19.trans (e19.trans r19)) (s20.trans (e20.trans r20)) (e148.trans r148))
        (fun regs3 h3 s19 => hk _ _ _ h3 (s19.trans (e19.trans r19)) (e148.trans r148))

/-- **A GKR layer's `Err` after freeing its first block** `B` (an inlined `deallocate`), through `EL`. -/
theorem ec_free {bL wb : List Hole} {w : List E} {B : Hole} {own : List Hole} {M : MachineState}
    (hc : ErrCommon env l t live0 R0 m0 regs M bc bL) (hres : regs .x25 = R0 .x10)
    (h8 : M.getMem (spOf R0 + 0x150#64) = allocW env + 8#64) (hw : WeightsAt R0 M w wb)
    (hh : HeapAt env live0 τ0 live M (bL ++ wb ++ (B :: own)) (vbbP l bc))
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + vbbP l bc) {l' : HoleList} (hdl : g.list.deallocate B.addr B.size = some l')
    {M1 : MachineState} {sp' A v : Word} {regs' : Reg → Word}
    (hf : FrameW (StepW env (live.erase B) sp') M M1) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hAd : A = allocW env)
    (hA' : AllocAtS env (M1.setMem A v) ⟨l', g.used - B.size⟩ (live.erase B))
    (hx2 : regs' .x2 = spOf R0) (hx26 : regs' .x26 = allocW env) (hx25 : regs' .x25 = regs .x25) :
    (ErrCommon env l t live0 R0 m0 regs' (M1.setMem A v) bc bL ∧ regs' .x25 = R0 .x10 ∧
      (M1.setMem A v).getMem (spOf R0 + 0x150#64) = allocW env + 8#64 ∧ WeightsAt R0 (M1.setMem A v) w wb ∧
      HeapAt env live0 τ0 (live.erase B) (M1.setMem A v) (bL ++ wb ++ own) (vbbP l bc)) ∧
      ∀ c, c < 0x5d0 → (M1.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) =
        M.getMem (spOf R0 + BitVec.ofNat 64 c) :=
  have H := V.el_free (el_of hc hres h8 hw hh) hA hτg hτ hdl hf hsp hAd hA' (regs' := elRegs env regs')
    (by simpa [elRegs, Function.update] using hx2) (by simpa [elRegs, Function.update] using hx26)
    (by simp [elRegs, Function.update]) (by simp [elRegs, Function.update]) (by simp [elRegs, Function.update])
    (by simpa [elRegs, Function.update] using hx25)
  ⟨H.1.parts, H.2⟩

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 2588 to 2602**: the children's `Vec` freed (skipped at capacity `0`), to `ErrL 2603`. -/
theorem v88 {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb : List Hole} {w : List E} {mR : MachineState} {P : Word} {n : Nat}
    (h : KL env l t live0 R0 m0 τ0 live regs m bc bL wb w mR P n n) (hx8 : regs .x8 = P)
    (hwd : (m.getMem (spOf R0 + 0x148#64)).toNat < errVariants)
    (hk : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2603 bL wb w →
      Run p i Q ret top rest m0 5206 regs' m') :
    Run p i Q ret top rest m0 5176 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have e70 : top + 18446744073709550240#64 = spOf R0 + 0x70#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e150 : top + 18446744073709550464#64 = spOf R0 + 0x150#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have g70 := hdr_win V (nD := 0) (c := 0x70) V.need hw (by decide) (by decide)
  have ge0 := hdr_win V (nD := 0) (c := 0xe0) V.need hw (by decide) (by decide)
  have g150 := hdr_win V (nD := 0) (c := 0x150) V.need hw (by decide) (by decide)
  have k70 : m.getMem (spOf R0 + 0x70#64) = mR.getMem (spOf R0 + 0x70#64) := h.fk 0x70 (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x8 = P :=
    ⟨h.common.fr.sp.trans V.sp_eq, h.common.alloc.trans hAW, hx8⟩
  by_cases hz : mR.getMem (spOf R0 + 0x70#64) = 0#64
  · have hz' : m.getMem (top + 18446744073709550240#64) = 0#64 := by rw [e70, k70]; exact hz
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [5206] with [hL, hz']
    all_goals subst hP
    all_goals simp only [e70, ee0, e150] at *
    · exact hk live _ _ ((h.rg ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x14 ..)
        (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans (h.common.alloc.trans hAW).symm)).toL
        (by rw [hz]; rfl) hwd) hcd
    · exact absurd hz' (by assumption)
  · have hcap0 : (mR.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 := fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    set B : Hole := ⟨P.toNat, alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)⟩
      with hBdef
    have hheap : HeapAt env live0 τ0 live m (bL ++ wb ++ (B :: layerErrRest 2603 (fun _ => 0#64) mR (spOf R0)))
        (vbbP l bc) := by
      have e := h.heap
      rw [ownK, childFrom_self] at e
      simpa only [vBuf, hcap0, ↓reduceIte, List.nil_append, List.singleton_append] using e
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hheap.budget
    have hb : B ∈ live :=
      hheap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hsh : ((m.getMem (spOf R0 + 0x70#64) <<< 4) + (m.getMem (spOf R0 + 0x70#64) <<< 3)).toNat =
        GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (GenF.Layouts.Vec.byteSize * (mR.getMem (spOf R0 + 0x70#64)).toNat)
      simp only [hBdef, GenF.Layouts.Vec.byteSize] at c1 c2 this ⊢
      rw [k70, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.shiftLeft_eq]
      omega
    have hz' : ¬ m.getMem (top + 18446744073709550240#64) = 0#64 := by rw [e70, k70]; exact hz
    have h150 : m.getMem (top + 18446744073709550464#64) = 0xa0002010#64 := by
      rw [e150, h.alloc8, hAW]; rfl
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P' at V
    rv_introT hR
    rv_symTH hp stop [5206] with [hL, hnD, hz', h150] using [hgD]
    all_goals subst hP
    all_goals simp only [e70, ee0, e150] at *
    all_goals try first
      | exact absurd (by assumption) hz'
      | (have hstk := V.stk; rw [toNat_neg (k := 1488) rfl (by omega)]; omega)
      | exact V.static h.common.fr.frame
      | exact AllocAtS.intro hA
      | rw [hsh]
    obtain ⟨⟨hc', hres', h8', hw', hh'⟩, kc⟩ := V.ec_free h.common h.res h.alloc8 h.weights hheap hA hτg hτ hd
      hret1_14 (by rw [V.sp_eq]) hAW.symm hret1_18 ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
      ((Tactic.rf_get_x26 ..).trans hAW.symm) (Tactic.rf_get_x25 ..)
    have he0 : MachineState.getMem m1 (spOf R0 + 0xe0#64) = m.getMem (spOf R0 + 0xe0#64) :=
      hret1_14 _ (notStep_frame (sp := spOf R0) (by omega) (by rw [V.sp_eq])
        (by rw [V.frame_toNat (by decide)]; omega))
    refine hk (live.erase B) _ _ ⟨hc', hres', h8',
      fun _ => (Tactic.rf_get_x14 ..).trans (he0.trans (kc 0xe0 (by decide)).symm),
      fun e => absurd e (by decide),
      ⟨fun e => absurd e (by decide), fun _ => by rw [kc 0x148 (by decide)]; exact hwd⟩,
      hw', ?_, ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩
      (MachineState.code_setMem.trans (hret1_19.trans hcd))
    rwa [lr2603_eq (fun _ => 0#64) _ (fun c hc => ((kc c (by
      simp only [kList, List.mem_cons, List.not_mem_nil, or_false] at hc; omega)).trans (h.fk c hc)).symm)] at hh'

end Vx

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC) in
/-- **A GKR layer's `Err` after a later child's `next_scalars`, run to `ErrG`** (labels 2482 to 2509 and 2588 to
2662): from `ErrL 2482` to `ErrG` at 2078. -/
theorem e2482 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need) {bL wb : List Hole} {w : List E}
    (h : ErrL env l t live0 R0 m0 τ0 live regs m bc 2482 bL wb w)
    (hk : ∀ live' regs' m', ErrG env l t live0 R0 m0 τ0 live' regs' m' bc bL wb w →
      Run p i Q ret top rest m0 4156 regs' m') :
    Run p i Q ret top rest m0 4964 regs m := by
  obtain ⟨-, hn⟩ := V.kl_init h
  have hs := V.sp_toNat
  have hlim := V.lim
  have h19 := h.stream rfl
  have hP : (m.setMem (spOf R0 + 0x70#64) (regs .x11)).getMem (spOf R0 + 0x148#64) =
      m.getMem (spOf R0 + 0x148#64) :=
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [V.frame_toNat (c := 0x70) (by decide), V.frame_toNat (c := 0x148) (by decide)]; omega))
  exact V.k82e h fun _ hK r8 r18 r20 r19 => V.k82 hDe hnD (Nat.succ_pos _) hn hK ⟨r8, r18, r20⟩
    fun _ _ _ hK2 s19 s148 => V.x82 hK2 (s148.trans hP) (by rw [s19, r19, h19]; decide)
      fun _ _ hK3 t8 tw => V.v88 hDe hnD hK3 t8 tw fun _ _ _ hE => e2603 V hDe hnD hE hk

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.e2482' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.e2482
