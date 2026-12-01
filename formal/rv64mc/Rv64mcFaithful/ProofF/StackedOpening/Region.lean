/-
  Rv64mcFaithful.ProofF.StackedOpening.Region

  The states of the drop region of `verify_stacked_opening` (`Rv64mc.GenF.Verifier.VerifyStackedOpening`, labels
  1337 to 1380: the drop of `Vec<StackClaim>`, a loop over its elements freeing each element's vectors, with four
  back edges) and the lemmas each of its parts closes with.

  **The state.** Every part keeps `St`: `sp`, the allocator's static in `s7` (`x23`), the memory kept since the
  region's entry `M0` outside `Wr` (the stack below `sp`, the allocator's static, the heap), the static data and the
  code. The heap is `HeapSt env M rem fin`: the allocator in memory with some blocks in use `lv`, the blocks still to
  free `rem` distinct and in use, and `lv.diff rem = fin`, the blocks in use once they are freed.

  **The elements** (`elemBlocks`, `elems`): an element is 80 bytes; its first word `-1` (the niche) means one vector
  of 16-byte elements at offsets 8 (capacity) and 16 (pointer), else two vectors, of 8-byte elements at 0 and 8 and
  of 16-byte elements at 24 and 32. The blocks are read from memory, so the elements' words must be kept: they lie
  in the claims' buffer `bB`, a block in use and freed after the loop (`keep_block`).

  ## Main definitions

  * `Wr`, `St`, `HeapSt`, `elemBlocks`, `elems`, `Fx`

  ## Main results

  * `heap_step`: one free and the caller's `used` update
  * `keep_block`, `frame_step`, `elems_congr`
-/

import Rv64mcFaithful.ProofF.StackedOpening.Defs
import Rv64mc.Tactic.SymT
import Rv64mc.GenF.Tmpl.Verifier.VerifyStackedOpening

namespace Rv64mc.ProofF.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)

/-- The region's write set: the stack below `sp`, the allocator's static, the heap. -/
def Wr (env : EnvH) (sp a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top)

/-- Every state's facts: `sp`, the allocator's static in `s7`, the memory outside `Wr` kept since `M0`, the static
data, the code. -/
def St (env : EnvH) (sp : Word) (M0 : MachineState) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp ∧ r .x23 = BitVec.ofNat 64 env.alloc.heap ∧ FrameW (Wr env sp) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **The heap's state**: the allocator in memory with the blocks `lv` in use, the blocks `rem` still to free
distinct and in use, `fin` the blocks in use once they are freed. -/
def HeapSt (env : EnvH) (M : MachineState) (rem fin : List Hole) : Prop :=
  ∃ lv, (∃ h, AllocAt env.alloc M h lv) ∧ rem.Nodup ∧ (∀ b ∈ rem, b ∈ lv) ∧ lv.diff rem = fin

/-- The blocks an element of `Vec<StackClaim>` at `c` owns, in the order the drop frees them. -/
def elemBlocks (M : MachineState) (c : Word) : List Hole :=
  if M.getMem c = 0xffffffffffffffff#64 then
    vecBlocks (M.getMem (c + 8#64)) (M.getMem (c + 16#64)) (M.getMem (c + 8#64) <<< 4)
  else
    vecBlocks (M.getMem c) (M.getMem (c + 8#64)) (M.getMem c <<< 3) ++
      vecBlocks (M.getMem (c + 24#64)) (M.getMem (c + 32#64)) (M.getMem (c + 24#64) <<< 4)

/-- The blocks of `k` elements from `c`. -/
def elems (M : MachineState) : Word → Nat → List Hole
  | _, 0 => []
  | c, k + 1 => elemBlocks M c ++ elems M (c + 80#64) k

/-- The region's fixed facts: the template, its links, `deallocate`'s proved contract (`DeallocSpecTC`) on the
image's allocator, the stack and the allocator. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needD : Nat) (sp : Word)
    (M0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hTC : Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + needD ≤ sp.toNat
  al : sp.toNat % 16 = 0
  used : env.alloc.usedOff = 0
  win : WindowsH env sp M0
  frame : sp.toNat + 0x380 ≤ 0xc0000000

/-- **The region's `deallocate` contract**, from the proved one (`deallocSpecT_of_specTC`). -/
theorem Fx.hD {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {sp : Word}
    {M0 : MachineState} (F : Fx env p i L needD sp M0) : DeallocSpecT env p L.deallocate.idx needD :=
  deallocSpecT_of_specTC F.hae F.hTC

variable {env : EnvH}

/-- The allocator's static's address as a word. -/
theorem heap_toNat : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by
  have := env.stat_le_stack; have := env.stackLimit.isLt
  rw [BitVec.toNat_ofNat]; omega

/-- The static holds `used`. -/
theorem stat_ge : 8 ≤ env.alloc.statSize :=
  (env.alloc_fields.2.2.1 env.alloc.usedOff (by simp)).2.trans' (by omega)

/-- The `HoleList`'s address as a number. -/
theorem list_toNat : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by
  have := env.stat_le_stack; have := env.stackLimit.isLt; have := stat_ge (env := env)
  rw [BitVec.toNat_add, heap_toNat, BitVec.toNat_ofNat]; omega

/-- `used` is in a window. -/
theorem used_win {top : Word} {m : MachineState} (hW : WindowsH env top m) (hs : env.stackLimit.toNat ≤ top.toNat) :
    inWindow (BitVec.ofNat 64 env.alloc.heap) 8 = true :=
  hW.alloc hs (by rw [heap_toNat]) (by rw [heap_toNat]; exact Nat.add_le_add_left stat_ge _)

/-- `used` is aligned. -/
theorem used_al : (BitVec.ofNat 64 env.alloc.heap).toNat % 8 = 0 := by
  rw [heap_toNat]; exact env.alloc_fields.1

/-- `used` holds no code. -/
theorem used_code {top : Word} {m m1 : MachineState} (hW : WindowsH env top m) (hs : env.stackLimit.toNat ≤ top.toNat)
    (hc : m1.code = m.code) : noCodeAt m1 (BitVec.ofNat 64 env.alloc.heap) 8 = true :=
  (hW.after hc).noCodeAt (used_win hW hs) (by decide)

/-- A store to `used` keeps the static data. -/
theorem static_used {m : MachineState} {v : Word} (hs : env.Static m) :
    env.Static (m.setMem (BitVec.ofNat 64 env.alloc.heap) v) := by
  refine EnvH.static_setMem hs ?_
  have := env.alloc_ok.2.2.2.2; have := stat_ge (env := env); rw [heap_toNat]; omega

/-- **A block in use and not freed is kept** by a free of `b`. -/
theorem keep_block {lv : List Hole} {b B : Hole} {top a : Word} (hB : B ∈ lv) (hne : B ≠ b)
    (ha : B.addr ≤ a.toNat) (ha' : a.toNat < B.stop) (hBt : B.stop ≤ env.alloc.top)
    (hBb : env.alloc.bottom ≤ B.addr) :
    ¬ MayWriteH env.stackLimit env.alloc lv [b] top (fun _ => False) a := by
  have hl := env.layout
  have ho := env.alloc_ok
  have hs := stat_ge (env := env)
  rintro (h | h | h | ⟨-, -, h⟩)
  · omega
  · exact h
  · unfold AllocEnv.Ok at ho; omega
  · exact h ⟨B, hB, by simpa using hne, ha, ha'⟩

/-- `deallocate`'s write set is in the region's. -/
theorem dealloc_sub {lv : List Hole} {b : Hole} {regs : Reg → Word} {M : MachineState} {sp a : Word}
    (h2 : regs .x2 = sp) (h : DeallocW env lv b regs M a) : Wr env sp a := by
  rcases h with h | h | h | ⟨h1, h2', -⟩
  · exact Or.inl (h2 ▸ h)
  · exact h.elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, h2'⟩)

/-- **One free, then `used` updated**: the heap's state with the freed block off the list. -/
theorem heap_step {m1 : MachineState} {lv rest fin : List Hole} {b : Hole} {x : Word}
    (hU : env.alloc.usedOff = 0) (hn : (b :: rest).Nodup) (hin : ∀ c ∈ b :: rest, c ∈ lv)
    (hd : lv.diff (b :: rest) = fin) (hp : ∃ h, AllocPend env.alloc m1 h (lv.erase b) b.size)
    (hx : x.toNat = b.size) :
    HeapSt env (m1.setMem (BitVec.ofNat 64 env.alloc.heap) (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - x)) rest
      fin := by
  obtain ⟨h, hp⟩ := hp
  have hxe : x = BitVec.ofNat 64 b.size := by
    apply BitVec.eq_of_toNat_eq; rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx ▸ x.isLt)]
  refine ⟨lv.erase b, ⟨h, hp.sub (by unfold usedAddr; rw [hU, Nat.add_zero]) (by rw [hxe])⟩,
    (List.nodup_cons.1 hn).2, fun c hc => ?_, by rw [← hd, List.diff_cons]⟩
  have hcb : c ≠ b := fun e => (List.nodup_cons.1 hn).1 (e ▸ hc)
  exact (List.mem_erase_of_ne hcb).2 (hin c (List.mem_cons_of_mem _ hc))

/-- **The region's frame after a free and the `used` update.** -/
theorem frame_step {M0 M m1 : MachineState} {lv : List Hole} {b : Hole} {regs : Reg → Word} {sp v : Word}
    (h0 : FrameW (Wr env sp) M0 M) (h2 : regs .x2 = sp)
    (hf : ∀ a, ¬ DeallocW env lv b regs M a → m1.getMem a = M.getMem a) :
    FrameW (Wr env sp) M0 (m1.setMem (BitVec.ofNat 64 env.alloc.heap) v) := by
  refine FrameW.setMem (FrameW.trans h0 hf fun a ha => dealloc_sub h2 ha) (Or.inr (Or.inl ?_))
  have := stat_ge (env := env); rw [heap_toNat]; omega

/-- **Words of a kept block after a free and the `used` update.** -/
theorem get_step {M m1 : MachineState} {lv : List Hole} {b B : Hole} {regs : Reg → Word} {a v : Word}
    (hf : ∀ a, ¬ DeallocW env lv b regs M a → m1.getMem a = M.getMem a) (hB : B ∈ lv) (hne : B ≠ b)
    (ha : B.addr ≤ a.toNat) (ha' : a.toNat < B.stop) (hBt : B.stop ≤ env.alloc.top)
    (hBb : env.alloc.bottom ≤ B.addr) :
    (m1.setMem (BitVec.ofNat 64 env.alloc.heap) v).getMem a = M.getMem a := by
  have hne' : a ≠ BitVec.ofNat 64 env.alloc.heap := by
    intro e
    have ho := env.alloc_ok
    have := stat_ge (env := env)
    have h1 := congrArg BitVec.toNat e
    rw [heap_toNat] at h1
    unfold AllocEnv.Ok at ho; omega
  rw [MachineState.getMem_setMem_ne hne']
  exact hf a (keep_block hB hne ha ha' hBt hBb)

/-- `c + o` as a number, inside the heap. -/
theorem add_toNat {c : Word} {o : Nat} (h : c.toNat + o ≤ env.alloc.top) (ho : o < 2 ^ 64) :
    (c + BitVec.ofNat 64 o).toNat = c.toNat + o := by
  have := env.heap_le_static; have := env.staticLo.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]; omega

/-- **The elements' blocks read the same** where their words are kept. -/
theorem elems_congr {M M' : MachineState} {lo hi : Nat} (hhi : hi ≤ env.alloc.top)
    (hM : ∀ a : Word, lo ≤ a.toNat → a.toNat < hi → M'.getMem a = M.getMem a) :
    ∀ k (c : Word), lo ≤ c.toNat → c.toNat + 80 * k ≤ hi → elems M' c k = elems M c k
  | 0, _, _, _ => rfl
  | k + 1, c, hl, hh => by
    have e : ∀ o : Nat, o ≤ 72 → M'.getMem (c + BitVec.ofNat 64 o) = M.getMem (c + BitVec.ofNat 64 o) := fun o ho =>
      hM _ (by rw [add_toNat (env := env) (by omega) (by omega)]; omega)
        (by rw [add_toNat (env := env) (by omega) (by omega)]; omega)
    have e0 : M'.getMem c = M.getMem c := hM _ hl (by omega)
    have e8 := e 8 (by omega); have e16 := e 16 (by omega); have e24 := e 24 (by omega)
    have e32 := e 32 (by omega)
    have h80 := add_toNat (env := env) (c := c) (o := 80) (by omega) (by omega)
    simp only [elems, elemBlocks] at e8 e16 e24 e32 ⊢
    rw [e0, e8, e16, e24, e32,
      elems_congr hhi hM k (c + 80#64) (by rw [h80]; omega) (by rw [h80]; omega)]

/-- A frame slot as a number. -/
theorem slot_toNat {sp : Word} {o : Nat} (hf : sp.toNat + 0x380 ≤ 0xc0000000) (ho : o < 0x380) :
    (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **A frame slot is in a window.** -/
theorem slot_win {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {sp : Word} {M0 : MachineState}
    (F : Fx env p i L needD sp M0) {o : Nat} (ho : o + 8 ≤ 0x380) :
    inWindow (sp + BitVec.ofNat 64 o) 8 = true := by
  have := F.room; have := F.frame
  exact F.win.stackObj (by rw [slot_toNat F.frame (by omega)]; omega) (by rw [slot_toNat F.frame (by omega)]; omega)

/-- **A frame slot is kept** since the region's entry. -/
theorem slot_eq {sp : Word} {M0 M : MachineState} (hf : FrameW (Wr env sp) M0 M)
    (hfr : sp.toNat + 0x380 ≤ 0xc0000000) (hst : env.stackLimit.toNat ≤ sp.toNat) {o : Nat} (ho : o + 8 ≤ 0x380) :
    M.getMem (sp + BitVec.ofNat 64 o) = M0.getMem (sp + BitVec.ofNat 64 o) := by
  refine hf _ ?_
  have e := slot_toNat (o := o) hfr (by omega)
  have := env.stat_le_stack; have := env.layout
  rintro (h | h | h) <;> omega

/-- **A block in use lies in the heap**, 8-aligned. -/
theorem block_in {M : MachineState} {h : LHeap} {lv : List Hole} {b : Hole} (hat : AllocAt env.alloc M h lv)
    (hb : b ∈ lv) : env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top ∧ 8 ∣ b.addr := by
  obtain ⟨⟨hbot, htop, hc, -⟩, -⟩ := hat
  have := hc.block b hb
  exact ⟨hbot ▸ this.2.2.2.1, htop ▸ this.2.2.2.2, this.2.1⟩

end Rv64mc.ProofF.StackedOpening
