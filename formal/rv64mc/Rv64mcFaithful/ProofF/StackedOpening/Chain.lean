/-
  Rv64mcFaithful.ProofF.StackedOpening.Chain

  **The drops of `verify_stacked_opening`'s locals before its epilogue** (`Rv64mc.GenF.Verifier.VerifyStackedOpening`,
  labels 1556 to 1593 and 1326 to 1449): ten vectors, each freed where its capacity is not zero (`deallocate`, then
  `used` lowered), and the claims' vector by `Loop.region_ok`. `drop_ok` is the region from label 1326, `drop_full_ok`
  from label 1556, whose two back edges (1583, 1593) enter label 1326: from the vectors' blocks in use and distinct
  (`HeapSt`), the run reaches label 1449 (the epilogue) with the allocator in memory and the blocks in use `fin`, those
  at entry less the freed ones, and the frame kept outside the stack below `sp`, the allocator and the heap.

  Each vector's part is one executor run with one call (`drop_part`, and `drop_partK` before the claims' loop, whose
  continuation also learns that the words of the blocks still to free are kept, `Keep`, since the loop reads the
  claims' elements from them). The vectors' capacity, pointer and size are read from frame slots, kept since the
  region's entry (`slot_eq`), so their blocks are named by the entry's memory `M0` (`blkS`, `blkA`, `blkB`, `blkG`,
  `blkJ`).

  ## Main definitions

  * `Mid`, `Keep`, `blkS`, `blkA`, `blkB`, `blkG`, `blkJ`, `blocks`

  ## Main results

  * `dropA_ok` to `dropJ_ok`: one vector each
  * `drop_ok`: the region from label 1326; `drop_full_ok`: from label 1556
-/

import Rv64mcFaithful.ProofF.StackedOpening.Loop

namespace Rv64mc.ProofF.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)

/-- Between two drops: `St`, `s0`, `s1`, `s6` and the blocks still to free `rem`. -/
def Mid (env : EnvH) (sp : Word) (M0 : MachineState) (fin : List Hole) (v8 v9 v22 : Word) (rem : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env sp M0 r M ∧ r .x8 = v8 ∧ r .x9 = v9 ∧ r .x22 = v22 ∧ HeapSt env M rem fin

/-- A vector whose capacity and pointer are frame slots at `c` and `q`, its elements of `2 ^ sh` bytes. -/
def blkS (M0 : MachineState) (sp : Word) (c q sh : Nat) : List Hole :=
  vecBlocks (M0.getMem (sp + BitVec.ofNat 64 c)) (M0.getMem (sp + BitVec.ofNat 64 q))
    (M0.getMem (sp + BitVec.ofNat 64 c) <<< sh)

/-- The vector of 32-byte elements at label 1326: its capacity in a slot, its pointer `vA` in `s5`. -/
def blkA (M0 : MachineState) (sp vA : Word) : List Hole :=
  vecBlocks (M0.getMem (sp + 0x290#64)) vA (M0.getMem (sp + 0x290#64) <<< 5)

/-- The claims' buffer: capacity in a slot, pointer `v9`, 80-byte elements. -/
def blkB (M0 : MachineState) (sp v9 : Word) : List Hole :=
  vecBlocks (M0.getMem (sp + 0x278#64)) v9 ((M0.getMem (sp + 0x278#64) <<< 6) + (M0.getMem (sp + 0x278#64) <<< 4))

/-- The last block: present where the slot at `0x110` is not zero, its pointer and size in bytes in slots. -/
def blkG (M0 : MachineState) (sp : Word) : List Hole :=
  vecBlocks (M0.getMem (sp + 0x110#64)) (M0.getMem (sp + 0x108#64)) (M0.getMem (sp + 0xf0#64))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {sp : Word}
  {M0 : MachineState} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {fin : List Hole}
  {v8 v9 v22 : Word}

/-- The continuation at a program counter, from `Mid`. -/
abbrev ContM (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (X : (Reg → Word) → MachineState → Prop) : Prop :=
  ∀ r M, X r M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- The words of the blocks `rm` read the same in `M'` as in `M`. -/
def Keep (rm : List Hole) (M' M : MachineState) : Prop :=
  ∀ B ∈ rm, ∀ a : Word, B.addr ≤ a.toNat → a.toNat < B.stop → M'.getMem a = M.getMem a

theorem Keep.trans {rm : List Hole} {M₂ M₁ M : MachineState} (h₂ : Keep rm M₂ M₁) (h₁ : Keep rm M₁ M) :
    Keep rm M₂ M := fun B hB a h1 h2 => (h₂ B hB a h1 h2).trans (h₁ B hB a h1 h2)

theorem Keep.mono {rm rm' : List Hole} {M' M : MachineState} (h : Keep rm M' M) (hs : ∀ B ∈ rm', B ∈ rm) :
    Keep rm' M' M := fun B hB => h B (hs B hB)

/-- The continuation of a drop before the claims' loop: `Mid`, the registers `E`, and the words of the blocks
still to free kept since the part's entry memory `M`. -/
abbrev ContK (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (X : (Reg → Word) → MachineState → Prop) (E : (Reg → Word) → Prop) (rm : List Hole)
    (M : MachineState) : Prop :=
  ∀ r M', X r M' → E r → Keep rm M' M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M'⟩

/-- The vector at label 1582: present where the slot at `0x138` is not zero, its pointer in a slot and its size in
bytes `v18` in `s2`. -/
def blkJ (M0 : MachineState) (sp v18 : Word) : List Hole :=
  vecBlocks (M0.getMem (sp + 0x138#64)) (M0.getMem (sp + 0x130#64)) v18

set_option hygiene false in
/-- One vector's drop: the executor to `pc` with `deallocate`'s contract at the block `b`, the side goals, then the
two continuations (capacity zero: nothing freed; else the block freed). The slots' equations `e…` and the block's
list `blk` are the caller's. -/
local macro "drop_part " pc:num b:term:max blk:term:max hx:term:max : tactic => `(tactic| (
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv $b
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 $hx))))
  rv_introT hR
  rv_symT hp stop [$pc] through [2858] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room,
    F.frame] using [hD]
  all_goals first
    | exact slot_win F (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
    | skip
  all_goals (try simp (disch := decide) only [es] at hc)
  all_goals (try simp (disch := decide) only [es])
  all_goals first
    | exact hin _ (by simp [blkS, blkA, blkB, blkG, vecBlocks, hc])
    | -- capacity zero: nothing freed
      (refine hk _ _ ?_
       exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by simpa [blkS, blkA, blkB, blkG, vecBlocks, hc] using hH⟩)
    | -- the block freed
      (have hb : $blk ++ rm = $b :: rm := by simp [blkS, blkA, blkB, blkG, vecBlocks, hc]
       rw [hb] at hnd hin hdf
       refine hk _ _ ?_
       exact ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
         by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
         heap_step F.used hnd hin hdf hret1_17 hret1_16⟩)))

set_option hygiene false in
/-- `drop_part` with `ContK`'s continuation (the registers `E` by `e`, the blocks still to free kept), stepping through
loop heads. The executor to `pc` with `deallocate`'s contract at the block `b`, the side goals, then the two
continuations (capacity zero: nothing freed; else the block freed). The slots' equations `e…` and the block's list `blk`
are the caller's. -/
local macro "drop_partK " pc:num b:term:max blk:term:max hx:term:max e:term:max : tactic => `(tactic| (
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv $b
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have es0 : M.getMem sp = M0.getMem sp := by simpa using es 0#64 (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 $hx))))
  rv_introT hR
  rv_symT hp stop [$pc] through * with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room,
    F.frame] using [hD]
  all_goals first
    | exact slot_win F (by omega)
    | exact (by simpa using slot_win F (o := 0) (by omega) : inWindow sp 8 = true)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
    | skip
  all_goals (try simp (disch := decide) only [es, es0] at hc)
  all_goals (try simp (disch := decide) only [es, es0])
  all_goals first
    | exact hin _ (by simp [blkS, blkA, blkB, blkG, blkJ, vecBlocks, hc])
    | -- capacity zero: nothing freed
      (refine hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by
         simpa [blkS, blkA, blkB, blkG, blkJ, vecBlocks, hc] using hH⟩ $e fun _ _ _ _ _ => rfl)
    | -- the block freed
      (have hb : $blk ++ rm = $b :: rm := by simp [blkS, blkA, blkB, blkG, blkJ, vecBlocks, hc]
       rw [hb] at hnd hin hdf
       refine hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
         by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
         heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ $e fun B hB a h1 h2 => ?_
       have hBl := hin B (List.mem_cons_of_mem _ hB)
       obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
       exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb)))

set_option rv_sym.heap true in
/-- The vector at slots `0x260`, `0x268` (16-byte elements), label 1393 to 1404. -/
theorem dropC_ok (F : Fx env p i L needD sp M0) {rm : List Hole}
    (hk : ContM p i Q ret top rest 2808 (Mid env sp M0 fin v8 v9 v22 rm)) {r : Reg → Word} {M : MachineState}
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0x260 0x268 4 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2786, ret, top⟩ :: rest, r, M⟩ := by
  drop_part 2808 ⟨(M0.getMem (sp + 0x268#64)).toNat, alignSize (M0.getMem (sp + 0x260#64) <<< 4).toNat⟩
    (blkS M0 sp 0x260 0x268 4) trivial

set_option rv_sym.heap true in
/-- The vector at slots `0xa0`, `0xd8` (8-byte elements), label 1404 to 1415. -/
theorem dropD_ok (F : Fx env p i L needD sp M0) {rm : List Hole}
    (hk : ContM p i Q ret top rest 2830 (Mid env sp M0 fin v8 v9 v22 rm)) {r : Reg → Word} {M : MachineState}
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0xa0 0xd8 3 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2808, ret, top⟩ :: rest, r, M⟩ := by
  drop_part 2830 ⟨(M0.getMem (sp + 0xd8#64)).toNat, alignSize (M0.getMem (sp + 0xa0#64) <<< 3).toNat⟩
    (blkS M0 sp 0xa0 0xd8 3) trivial

set_option rv_sym.heap true in
/-- The vector at slots `0xd0`, `0xb8` (8-byte elements), label 1415 to 1426. -/
theorem dropE_ok (F : Fx env p i L needD sp M0) {rm : List Hole}
    (hk : ContM p i Q ret top rest 2852 (Mid env sp M0 fin v8 v9 v22 rm)) {r : Reg → Word} {M : MachineState}
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0xd0 0xb8 3 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2830, ret, top⟩ :: rest, r, M⟩ := by
  drop_part 2852 ⟨(M0.getMem (sp + 0xb8#64)).toNat, alignSize (M0.getMem (sp + 0xd0#64) <<< 3).toNat⟩
    (blkS M0 sp 0xd0 0xb8 3) trivial

set_option rv_sym.heap true in
/-- The vector at slots `0x1f0`, `0x1f8` (16-byte elements), label 1426 to 1438; `s1` takes `s6`. -/
theorem dropF_ok (F : Fx env p i L needD sp M0) {rm : List Hole}
    (hk : ContM p i Q ret top rest 2876 (Mid env sp M0 fin v8 v22 v22 rm)) {r : Reg → Word} {M : MachineState}
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0x1f0 0x1f8 4 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2852, ret, top⟩ :: rest, r, M⟩ := by
  drop_part 2876 ⟨(M0.getMem (sp + 0x1f8#64)).toNat, alignSize (M0.getMem (sp + 0x1f0#64) <<< 4).toNat⟩
    (blkS M0 sp 0x1f0 0x1f8 4) trivial

set_option rv_sym.heap true in
/-- The block at slots `0x110` (present), `0x108` (pointer), `0xf0` (bytes), label 1438 to 1449. -/
theorem dropG_ok (F : Fx env p i L needD sp M0) {rm : List Hole}
    (hk : ContM p i Q ret top rest 2898 (Mid env sp M0 fin v8 v9 v22 rm)) {r : Reg → Word} {M : MachineState}
    (hI : Mid env sp M0 fin v8 v9 v22 (blkG M0 sp ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2876, ret, top⟩ :: rest, r, M⟩ := by
  drop_part 2898 ⟨(M0.getMem (sp + 0x108#64)).toNat, alignSize (M0.getMem (sp + 0xf0#64)).toNat⟩
    (blkG M0 sp) trivial

set_option rv_sym.heap true in
/-- The claims' buffer, its pointer in `s1`, label 1380 to 1393. -/
theorem dropB_ok (F : Fx env p i L needD sp M0) {rm : List Hole}
    (hk : ContM p i Q ret top rest 2786 (Mid env sp M0 fin v8 v9 v22 rm)) {r : Reg → Word} {M : MachineState}
    (hI : Mid env sp M0 fin v8 v9 v22 (blkB M0 sp v9 ++ rm) r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2760, ret, top⟩ :: rest, r, M⟩ := by
  drop_part 2786 ⟨v9.toNat, alignSize ((M0.getMem (sp + 0x278#64) <<< 6) + (M0.getMem (sp + 0x278#64) <<< 4)).toNat⟩
    (blkB M0 sp v9) trivial

set_option rv_sym.heap true in
/-- The vector at slots `0x128`, `0` (16-byte elements), label 1556 to 1571; `s0` takes `s9`, `s6` takes `s1`. -/
theorem dropH_ok (F : Fx env p i L needD sp M0) {rm : List Hole} {vA v18 : Word} {v25 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk : ContK p i Q ret top rest 3142 (Mid env sp M0 fin v25 v9 v9 rm) (fun r => r .x21 = vA ∧ r .x18 = v18) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0x128 0 4 ++ rm) r M) (h21 : r .x21 = vA) (h18 : r .x18 = v18)
    (h25 : r .x25 = v25) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3112, ret, top⟩ :: rest, r, M⟩ := by
  drop_partK 3142 ⟨(M0.getMem (sp + 0#64)).toNat, alignSize (M0.getMem (sp + 0x128#64) <<< 4).toNat⟩
    (blkS M0 sp 0x128 0 4) (And.intro h18 (And.intro h21 h25)) ⟨rfl, rfl⟩

set_option rv_sym.heap true in
/-- The vector at slots `0x220`, `0x228` (8-byte elements), label 1571 to 1582. -/
theorem dropI_ok (F : Fx env p i L needD sp M0) {rm : List Hole} {vA v18 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk : ContK p i Q ret top rest 3164 (Mid env sp M0 fin v8 v9 v22 rm) (fun r => r .x21 = vA ∧ r .x18 = v18) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkS M0 sp 0x220 0x228 3 ++ rm) r M) (h21 : r .x21 = vA) (h18 : r .x18 = v18) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3142, ret, top⟩ :: rest, r, M⟩ := by
  drop_partK 3164 ⟨(M0.getMem (sp + 0x228#64)).toNat, alignSize (M0.getMem (sp + 0x220#64) <<< 3).toNat⟩
    (blkS M0 sp 0x220 0x228 3) (And.intro h18 h21) ⟨rfl, rfl⟩

set_option rv_sym.heap true in
/-- The block at label 1582 (`blkJ`), then label 1326 by either back edge (1583, 1593). -/
theorem dropJ_ok (F : Fx env p i L needD sp M0) {rm : List Hole} {vA : Word} {v18 : Word} {r : Reg → Word}
    {M : MachineState}
    (hk : ContK p i Q ret top rest 2652 (Mid env sp M0 fin v8 v9 v22 rm) (· .x21 = vA) rm M)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkJ M0 sp v18 ++ rm) r M) (h21 : r .x21 = vA) (h18 : r .x18 = v18) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3164, ret, top⟩ :: rest, r, M⟩ := by
  drop_partK 2652 ⟨(M0.getMem (sp + 0x130#64)).toNat, alignSize v18.toNat⟩
    (blkJ M0 sp v18) (And.intro h21 h18) rfl

set_option rv_sym.heap true in
/-- The vector of 32-byte elements, its pointer in `s5`, label 1326 to 1337. Its continuation also learns that the
words of every block still to free are kept: the claims' loop reads its elements from them. -/
theorem dropA_ok (F : Fx env p i L needD sp M0) {rm : List Hole} {vA : Word} {r : Reg → Word} {M : MachineState}
    (hk : ∀ r' M', Mid env sp M0 fin v8 v9 v22 rm r' M' →
      (∀ B ∈ rm, ∀ a : Word, B.addr ≤ a.toNat → a.toNat < B.stop → M'.getMem a = M.getMem a) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2674, ret, top⟩ :: rest, r', M'⟩)
    (hI : Mid env sp M0 fin v8 v9 v22 (blkA M0 sp vA ++ rm) r M) (h21 : r .x21 = vA) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2652, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9, h22, hH⟩ := hI
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hD := F.hD lv ⟨vA.toNat, alignSize (M0.getMem (sp + 0x290#64) <<< 5).toNat⟩
  have es : ∀ x : Word, x.toNat + 8 ≤ 0x380 → M.getMem (sp + x) = M0.getMem (sp + x) := fun x hx => by
    have := slot_eq hf F.frame (by omega) (o := x.toNat) hx; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hR := And.intro h2 (And.intro h23 (And.intro h8 (And.intro h9 (And.intro h22 h21))))
  rv_introT hR
  rv_symT hp stop [2674] with [hL, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
    using [hD]
  all_goals try first
    | exact slot_win F (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
  all_goals simp (disch := decide) only [es] at hc
  all_goals (try simp (disch := decide) only [es])
  all_goals try first
    | exact hin _ (by simp [blkA, vecBlocks, hc])
    | (refine hk _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by simpa [blkA, vecBlocks, hc] using hH⟩
        fun _ _ _ _ _ => rfl)
  have hb : blkA M0 sp vA ++ rm = ⟨vA.toNat, alignSize (M0.getMem (sp + 0x290#64) <<< 5).toNat⟩ :: rm := by
    simp [blkA, vecBlocks, hc]
  rw [hb] at hnd hin hdf
  refine hk _ _ ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
    by rw [MachineState.code_setMem, hret1_18, hcode]⟩, rfl, rfl, rfl,
    heap_step F.used hnd hin hdf hret1_17 hret1_16⟩ fun B hB a h1 h2 => ?_
  have hBl := hin B (List.mem_cons_of_mem _ hB)
  obtain ⟨hBb, hBt, -⟩ := block_in hat hBl
  exact get_step hret1_14 hBl (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hB)) h1 h2 hBt hBb

/-- The blocks the region frees, in order. -/
def blocks (M0 : MachineState) (sp vA v9 : Word) : List Hole :=
  blkA M0 sp vA ++ (elems M0 v9 (M0.getMem (sp + 0x288#64)).toNat ++ (blkB M0 sp v9 ++
    (blkS M0 sp 0x260 0x268 4 ++ (blkS M0 sp 0xa0 0xd8 3 ++ (blkS M0 sp 0xd0 0xb8 3 ++
      (blkS M0 sp 0x1f0 0x1f8 4 ++ (blkG M0 sp ++ [])))))))

theorem le_alignSize (s : Nat) : s ≤ alignSize s := by
  unfold alignSize alignUp; have := Nat.div_add_mod (max s minSize + 8 - 1) 8; omega

/-- **The drop region of `verify_stacked_opening`** (labels 1326 to 1449): from the frame's vectors, their blocks
in use and distinct, the claims' length at most their capacity and their buffer's size in range, the run reaches
the epilogue with every block freed, the allocator in memory with the blocks in use `fin`, the frame kept, `s1`
holding `s6`'s value (the function's result). -/
theorem drop_ok (F : Fx env p i L needD sp M0) {vA w9 : Word}
    (hk : ContM p i Q ret top rest 2898 (Mid env sp M0 fin v8 v22 v22 []))
    {r : Reg → Word} {M : MachineState} (hI : Mid env sp M0 fin v8 w9 v22 (blocks M0 sp vA v9) r M)
    (hK : Keep (blocks M0 sp vA v9) M M0) (h21 : r .x21 = vA) (h9 : M0.getMem (sp + 0x280#64) = v9)
    (hlen : (M0.getMem (sp + 0x288#64)).toNat ≤ (M0.getMem (sp + 0x278#64)).toNat)
    (hcap : 80 * (M0.getMem (sp + 0x278#64)).toNat < 2 ^ 64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2652, ret, top⟩ :: rest, r, M⟩ := by
  set c := M0.getMem (sp + 0x278#64)
  set bB : Hole := ⟨v9.toNat, alignSize ((c <<< 6) + (c <<< 4)).toNat⟩
  have hx : Cont p i Q ret top rest (Exit env sp M0 (blkB M0 sp v9 ++
      (blkS M0 sp 0x260 0x268 4 ++ (blkS M0 sp 0xa0 0xd8 3 ++ (blkS M0 sp 0xd0 0xb8 3 ++
        (blkS M0 sp 0x1f0 0x1f8 4 ++ (blkG M0 sp ++ [])))))) fin v8 v9 v22) := fun r2 M2 h2 =>
    dropB_ok F (fun _ _ h => dropC_ok F (fun _ _ h => dropD_ok F (fun _ _ h => dropE_ok F
      (fun _ _ h => dropF_ok F (fun _ _ h => dropG_ok F hk h) h) h) h) h) h2
  refine dropA_ok F (fun r1 M1 hM hkeep => ?_) hI h21
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, h8, h9', h22, hH⟩ := hM
  have hfr := F.frame
  have hroom := F.room
  have hl : M1.getMem (sp + 0x288#64) = M0.getMem (sp + 0x288#64) := slot_eq hf F.frame (by omega) (o := 0x288)
    (by omega)
  have h9M : M1.getMem (sp + 0x280#64) = v9 := by rw [← h9]; exact slot_eq hf F.frame (by omega) (o := 0x280) (by omega)
  by_cases hz : (M0.getMem (sp + 0x288#64)).toNat = 0
  · refine region_ok (bB := bB) F hx ⟨h2, h23, hf, hS, hcode⟩ h8 h22 h9M (fun h => (h (by rw [hl]; exact hz)).elim) ?_
    rw [hl, hz]; simpa [hz, elems] using hH
  have hc0 : c ≠ 0#64 := fun e => hz (by have := congrArg BitVec.toNat e; simp at this; omega)
  have hBl : bB ∈ blkB M0 sp v9 := by simp [blkB, vecBlocks, hc0, bB, c]
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hBlv := hin bB (List.mem_append_right _ (List.mem_append_left _ hBl))
  obtain ⟨hBb, hBt, hBa⟩ := block_in hat hBlv
  have hsz : ((c <<< 6) + (c <<< 4)).toNat = 80 * c.toNat := by
    rw [shl_80, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap
  have hsize : 80 * c.toNat ≤ bB.size := by
    show 80 * c.toNat ≤ alignSize ((c <<< 6) + (c <<< 4)).toNat
    rw [hsz]; exact le_alignSize _
  have hstop : bB.stop = v9.toNat + bB.size := rfl
  have hkeepB : ∀ a : Word, bB.addr ≤ a.toNat → a.toNat < bB.stop → M1.getMem a = M0.getMem a :=
    fun a h1 h2 => (hkeep bB (List.mem_append_right _ (List.mem_append_left _ hBl)) a h1 h2).trans
      (hK bB (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hBl))) a h1 h2)
  have he := elems_congr hBt hkeepB (M0.getMem (sp + 0x288#64)).toNat v9 (le_refl _) (by omega)
  refine region_ok (bB := bB) F hx ⟨h2, h23, hf, hS, hcode⟩ h8 h22 h9M
    (fun _ => ⟨List.mem_append_left _ hBl, hBb, hBt, rfl, by rw [hl]; omega, by
      have : 8 ∣ v9.toNat := hBa; omega⟩) ?_
  rw [hl, he]
  exact hH

/-- **The drop region of `verify_stacked_opening` from label 1556**: three more drops (`dropH_ok`, `dropI_ok`,
`dropJ_ok`), whose two back edges (1583, 1593) enter label 1326, then `drop_ok`. -/
theorem drop_full_ok (F : Fx env p i L needD sp M0) {vA v18 v25 w9 : Word}
    (hk : ContM p i Q ret top rest 2898 (Mid env sp M0 fin v25 w9 w9 []))
    {r : Reg → Word}
    (hI : Mid env sp M0 fin v8 w9 v22 (blkS M0 sp 0x128 0 4 ++ (blkS M0 sp 0x220 0x228 3 ++
      (blkJ M0 sp v18 ++ blocks M0 sp vA v9))) r M0)
    (h21 : r .x21 = vA) (h18 : r .x18 = v18) (h25 : r .x25 = v25) (h9 : M0.getMem (sp + 0x280#64) = v9)
    (hlen : (M0.getMem (sp + 0x288#64)).toNat ≤ (M0.getMem (sp + 0x278#64)).toNat)
    (hcap : 80 * (M0.getMem (sp + 0x278#64)).toNat < 2 ^ 64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3112, ret, top⟩ :: rest, r, M0⟩ :=
  dropH_ok F (fun _ _ hM1 hE1 hK1 => dropI_ok F (fun _ _ hM2 hE2 hK2 => dropJ_ok F
    (fun _ _ hM3 hE3 hK3 => drop_ok F hk hM3
      (hK3.trans ((hK2.mono fun _ hB => List.mem_append_right _ hB).trans
        (hK1.mono fun _ hB => List.mem_append_right _ (List.mem_append_right _ hB)))) hE3 h9 hlen hcap)
    hM2 hE2.1 hE2.2) hM1 hE1.1 hE1.2) hI h21 h18 h25

end Rv64mc.ProofF.StackedOpening

/-- info: 'Rv64mc.ProofF.StackedOpening.drop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.StackedOpening.drop_ok

/-- info: 'Rv64mc.ProofF.StackedOpening.drop_full_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.StackedOpening.drop_full_ok
