/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.State

  The states of `verify_layer`'s `from_iter` between its parts, and the arithmetic its addresses need.

  **The frame** (`Wr`): the contract's write set without the slot: the stack below the entry `top`, the allocator's
  static, the heap outside the blocks in use at the entry. A region `StableAt` lies outside it (`stable_keep`).

  **The frame's words** (`Sl`): the thirteen saved registers, the slot's address, the result's pointer and capacity, at
  `top - 176 + 0x48 …` as the prologue and the allocation leave them.

  **The loop's head** (`LI`, label 64): `k + 1` products left of `n`, the count done in `s11`, the cursor `s10` 8 bytes
  into the next element of the buffer `q`, the lane weights' pointer and the two loop bounds in the frame, the frame
  `Wr` from the entry, the allocator with `B` in use, the products so far. **The exit** (`XI`, label 148): `n` products
  in the buffer `q` of capacity `cap` owning `bs`, the heap's summary at its drift.

  ## Main definitions

  * `Wr`, `prod`, `Sl`, `LI`, `XI`

  ## Main results

  * `stable_keep`, `lane_eq`, `col_eq`, `q_sub8`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Alloc.Vec

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.Spec.Keccak.NextWeights (products)

/-- The contract's write set without the slot, from the entry's stack top `top`. -/
def Wr (env : EnvH) (top : Word) (live : List Hole) : Word → Prop :=
  MayWriteH env.stackLimit env.alloc live [] top fun _ => False

/-- The product at `j`: `lane_weights[j / 64] * eq_z[j % 64]`. -/
def prod (ws zs : List E) (j : Nat) : E := ws.getD (j / 64) 0 * zs.getD (j % 64) 0

/-- **The frame's words**: the saved registers (`ret` and the twelve callee-saved), the slot's address, the result's
pointer `q` and capacity word `cw`. -/
def Sl (top ret : Word) (regs : Reg → Word) (q cw : Word) (M : MachineState) : Prop :=
  M.getMem (top + 0xfffffffffffffff8#64) = ret ∧ M.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
    M.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
    M.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
    M.getMem (top + 0xffffffffffffffc8#64) = regs .x21 ∧ M.getMem (top + 0xffffffffffffffc0#64) = regs .x22 ∧
    M.getMem (top + 0xffffffffffffffb8#64) = regs .x23 ∧ M.getMem (top + 0xffffffffffffffb0#64) = regs .x24 ∧
    M.getMem (top + 0xffffffffffffffa8#64) = regs .x25 ∧ M.getMem (top + 0xffffffffffffffa0#64) = regs .x26 ∧
    M.getMem (top + 0xffffffffffffff98#64) = regs .x27 ∧ M.getMem (top + 0xffffffffffffff60#64) = regs .x10 ∧
    M.getMem (top + 0xffffffffffffff50#64) = q ∧ M.getMem (top + 0xffffffffffffff58#64) = cw

/-- **The loop's head** (label 64) with `k + 1` of the `n` products left. -/
def LI (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live : List Hole) (h1 : LHeap)
    (B : Hole) (A V q w18 w28 : Word) (ws zs : List E) (s n : Nat) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  k < n ∧ R .x2 = top + 0xffffffffffffff50#64 ∧ R .x20 = BitVec.ofNat 64 s ∧
    R .x27 = BitVec.ofNat 64 (n - (k + 1)) ∧ R .x25 = V ∧ R .x26 = q + BitVec.ofNat 64 (16 * (n - (k + 1)) + 8) ∧
    Sl top ret regs q (BitVec.ofNat 64 n) M ∧ M.getMem (top + 0xffffffffffffff70#64) = A ∧
    M.getMem (top + 0xffffffffffffff78#64) = w28 ∧ M.getMem (top + 0xffffffffffffff68#64) = w18 ∧
    FrameW (Wr env top live) m M ∧ AllocAt env.alloc M h1 (B :: live) ∧ env.Static M ∧ M.code = m.code ∧
    ∀ j < n - (k + 1), EAtH M (q + BitVec.ofNat 64 (16 * j)) (Model.limbs (prod ws zs (s + j)))

/-- **The exit** (label 148): `n` products in the buffer `q` of capacity `cap`, owning `bs`; the heap's summary. -/
def XI (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live : List Hole) (τ D : Nat)
    (bs : List Hole) (q : Word) (cap : Nat) (ws zs : List E) (s n : Nat) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 0xffffffffffffff50#64 ∧ R .x27 = BitVec.ofNat 64 n ∧ Sl top ret regs q (BitVec.ofNat 64 cap) M ∧
    n ≤ cap ∧ cap < 2 ^ 64 ∧ q.toNat + 16 * cap < 2 ^ 64 ∧ BufH q (16 * cap) bs ∧
    (n = 0 ∨ q.toNat + 16 * n ≤ env.alloc.top) ∧
    HeapPost env.alloc live [] τ D (fun lv => lv = bs ++ live ∧ ∀ b ∈ bs, b ∉ live) M ∧
    FrameW (Wr env top live) m M ∧ env.Static M ∧ M.code = m.code ∧
    ∀ j < n, EAtH M (q + BitVec.ofNat 64 (16 * j)) (Model.limbs (prod ws zs (s + j)))

/-- **After the allocation** (label 51): the frame's words, the write set, the allocator with the buffer `B` in use,
the iterator in `a1`, the buffer's pointer in `a3`, the range's start in `s4` and end in `s0`. -/
def C102 (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live : List Hole) (h1 : LHeap)
    (B : Hole) (it q : Word) (s n : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff50#64 ∧ R .x8 = BitVec.ofNat 64 (s + n) ∧ R .x20 = BitVec.ofNat 64 s ∧
    R .x11 = it ∧ R .x13 = q ∧ Sl top ret regs q (BitVec.ofNat 64 n) M ∧ FrameW (Wr env top live) m M ∧
    AllocAt env.alloc M h1 (B :: live) ∧ env.Static M ∧ M.code = m.code

/-- **A stable region is outside the write set**: on the caller's stack or inside a block in use. -/
theorem stable_not_wr {env : EnvH} {top a : Word} {n : Nat} {live : List Hole} (h : StableAt live top a n)
    (htop : env.stackLimit.toNat ≤ top.toNat)
    (hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top)
    {x : Word} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + n) : ¬ Wr env top live x := by
  have hl := env.layout
  have hs := env.stat_le_stack
  have ho := env.alloc_ok.2.2.1
  rintro (⟨hx0, hx⟩ | hx | ⟨hs1, hs2⟩ | ⟨hh1, hh2, hp⟩)
  · rcases h.2 with h | ⟨b, hb, -, -, hb2⟩
    · omega
    · have := hlive b hb; omega
  · exact hx
  · rcases h.2 with h | ⟨b, hb, -, hb1, hb2⟩
    · omega
    · have := hlive b hb; omega
  · rcases h.2 with h | ⟨b, hb, -, hb1, hb2⟩
    · omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop] at hb2 ⊢; omega⟩

/-- The lane's offset: `j >>> 6 <<< 4` is `16 (j / 64)`. -/
theorem lane_eq {j : Nat} (hj : j < 2 ^ 64) : BitVec.ofNat 64 j >>> 6 <<< 4 = BitVec.ofNat 64 (16 * (j / 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hj]
  omega

/-- The column's offset: `(j & 63) <<< 4` is `16 (j % 64)`. -/
theorem col_eq {j : Nat} (hj : j < 2 ^ 64) :
    (BitVec.ofNat 64 j &&& 63#64) <<< 4 = BitVec.ofNat 64 (16 * (j % 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hj, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The store 8 bytes below the cursor. -/
theorem q_sub8 (q : Word) (c : Nat) :
    q + BitVec.ofNat 64 (16 * c + 8) + 18446744073709551608#64 = q + BitVec.ofNat 64 (16 * c) := by
  rw [BitVec.add_assoc, show (18446744073709551608#64 : Word) = -(8#64) from rfl, BitVec.ofNat_add,
    BitVec.add_assoc, show BitVec.ofNat 64 8 + -(8#64) = 0#64 from rfl, BitVec.add_zero]

/-- **A stable region lies in a window.** -/
theorem stable_win {env : EnvH} {top a : Word} {n : Nat} {live : List Hole} {m : MachineState}
    (h : StableAt live top a n) (hW : WindowsH env top m) (htop : env.stackLimit.toNat ≤ top.toNat)
    (hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top) :
    (0x10000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x78000000) ∨
      (0xa0000000 ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) := by
  have := hW.stackLimit_ge
  have := hW.heap_ge
  have := hW.heapEnd_le
  rcases h.2 with h | ⟨b, hb, -, h1, h2⟩
  · exact .inr ⟨by omega, h.2⟩
  · have := hlive b hb
    simp only [Hole.stop] at h2 this
    exact .inl ⟨by omega, by omega⟩

/-- **A word of a stable region reads as at the entry** through the write set. -/
theorem stable_rd {env : EnvH} {top a : Word} {n k : Nat} {live : List Hole} {m M : MachineState}
    (hF : FrameW (Wr env top live) m M) (h : StableAt live top a n) (htop : env.stackLimit.toNat ≤ top.toNat)
    (hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top) (hk : k + 8 ≤ n)
    (hn : a.toNat + n < 2 ^ 64) : M.getMem (a + BitVec.ofNat 64 k) = m.getMem (a + BitVec.ofNat 64 k) :=
  hF _ (stable_not_wr h htop hlive (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega))

/-- **An element's limbs**, from `EListAt`. -/
theorem elist_rd {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) {k : Nat}
    (hk : k < es.length) : m.getMem (a + BitVec.ofNat 64 (16 * k)) = es[k].1 ∧
      m.getMem (a + BitVec.ofNat 64 (16 * k) + 8#64) = es[k].2 := by
  have := h.2 k hk
  unfold EAt at this
  simpa [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] using this

/-- `a + (k + d)` as `a + k + d`. -/
theorem add_ofNat_add (a : Word) (k d : Nat) :
    a + BitVec.ofNat 64 (k + d) = a + BitVec.ofNat 64 k + BitVec.ofNat 64 d := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- **Three stores into a `Vec` header at `x`** leave every word off it. -/
theorem st3 {M : MachineState} {a x v0 v1 v2 : Word} (hx : x.toNat + 24 ≤ 2 ^ 64)
    (ha : a.toNat < x.toNat ∨ x.toNat + 24 ≤ a.toNat) :
    (((M.setMem x v0).setMem (x + 8#64) v1).setMem (x + 16#64) v2).getMem a = M.getMem a := by
  have e8 : (x + 8#64).toNat = x.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (x + 16#64).toNat = x.toNat + 16 := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (fun h => by rw [h, e16] at ha; omega),
    MachineState.getMem_setMem_ne (fun h => by rw [h, e8] at ha; omega),
    MachineState.getMem_setMem_ne (fun h => by rw [h] at ha; omega)]

/-- **The products' elements.** -/
theorem products_getElem {ws zs : List E} {s e k : Nat} (h : k < (products ws zs s e).length) :
    (products ws zs s e)[k] = prod ws zs (s + k) := by
  simp [products, prod]

theorem products_length (ws zs : List E) (s e : Nat) : (products ws zs s e).length = e - s := by
  simp [products]

/-- **The newest block is apart from the others in use and from the holes.** -/
theorem fresh_apart {l : HoleList} {B : Hole} {live : List Hole} (hc : Canon l (B :: live)) {x : Nat}
    (hx : B.Mem x) : (∀ b ∈ live, ¬ b.Mem x) ∧ ∀ g ∈ l.holes, ¬ g.Mem x := by
  refine ⟨fun b hb => ?_, fun g hg hgx => (hc.hole_live hg (List.mem_cons_self ..)).not_mem hgx hx⟩
  exact ((List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 b hb).not_mem hx

/-- `(j & 63)` as a number. -/
theorem and63 {j : Nat} (hj : j < 2 ^ 64) : (BitVec.ofNat 64 j &&& 63#64).toNat = j % 64 := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hj, show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- Two stores read off both. -/
theorem st2 {M : MachineState} {a x0 x1 v0 v1 : Word} (h0 : a ≠ x0) (h1 : a ≠ x1) :
    ((M.setMem x0 v0).setMem x1 v1).getMem a = M.getMem a := by
  rw [MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h0]

theorem ne_of_toNat {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (by rw [e])

/-- **The range's length as the code counts it**: `e - s` masked to `0` when `s > e` (the legacy
`FromIterET.cnt_toNat`, restated here so as not to import the legacy proof). -/
theorem cnt_toNat (s e : Word) :
    ((BinOp.ult.eval e (e - s) + 18446744073709551615#64) &&& (e - s)).toNat = e.toNat - s.toNat := by
  simp only [BinOp.eval, BitVec.ult]
  by_cases h : s.toNat ≤ e.toNat
  · have hd : (e - s).toNat = e.toNat - s.toNat := by rw [BitVec.toNat_sub]; omega
    have hlt : ¬ (e.toNat < (e - s).toNat) := by omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (0 : Word) + 18446744073709551615#64 = BitVec.allOnes 64 by decide, BitVec.allOnes_and, hd]
  · have hd : (e - s).toNat = 2 ^ 64 - s.toNat + e.toNat := by rw [BitVec.toNat_sub]; have := s.isLt; omega
    have hlt : e.toNat < (e - s).toNat := by have := s.isLt; omega
    simp only [hlt, decide_true, ↓reduceIte]
    rw [show (1 : Word) + 18446744073709551615#64 = 0#64 by decide, BitVec.zero_and]
    simp only [BitVec.toNat_ofNat]
    omega

theorem cnt_eq {s e : Nat} (hs : s < 2 ^ 64) (he : e < 2 ^ 64) :
    ((BinOp.ult.eval (BitVec.ofNat 64 e) (BitVec.ofNat 64 e - BitVec.ofNat 64 s) + 18446744073709551615#64) &&&
      (BitVec.ofNat 64 e - BitVec.ofNat 64 s)) = BitVec.ofNat 64 (e - s) := by
  apply BitVec.eq_of_toNat_eq
  rw [cnt_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (by omega)]

theorem shl4 (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **No capacity overflow** for at most `1600` elements. -/
theorem ovf_zero {n : Nat} (hn : n ≤ 1600) :
    (BinOp.ult.eval 0#64 (BitVec.ofNat 64 n >>> 60) |||
      BinOp.ult.eval 9223372036854775800#64 (BitVec.ofNat 64 (16 * n))) = 0#64 := by
  have h1 : BitVec.ofNat 64 n >>> 60 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have h2 : BitVec.ult 9223372036854775800#64 (BitVec.ofNat 64 (16 * n)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  simp only [BinOp.eval, h1, h2, Bool.false_eq_true, ↓reduceIte]
  decide

/-- **The hole list's headers**, as `allocate_first_fit` reads them, from the allocator in memory. -/
theorem holes_of_alloc {env : EnvH} (hae : env.alloc = AllocEnv.image) {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : AllocAt env.alloc M g lv) :
    HolesAt (memNat M) 0 8 ((0xa0002008#64 + 8#64).toNat + 8) g.list.holes := by
  have := h.2.2.2.2.2.2
  rw [hae] at this
  exact this

/-- **`eq_z` as the loop reads it**: its pointer and length in the header, its buffer a block in use. -/
theorem zs_facts {m : MachineState} {V top : Word} {xs : List (Word × Word)} {zbs live : List Hole}
    {l : HoleList} (hc : Canon l live) (h : EVecAtH m V xs zbs) (hz : ∀ b ∈ zbs, b ∈ live)
    (h64 : 64 ≤ xs.length) :
    ∃ Zp, m.getMem (V + 8#64) = Zp ∧ m.getMem (V + 16#64) = BitVec.ofNat 64 xs.length ∧
      StableAt live top Zp (16 * xs.length) ∧ EListAt m Zp xs := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, hl, hle, -, hpc, hbuf, hebs, hel, hbs⟩ := h
  simp only [GenF.Layouts.E.byteSize] at hpc hbuf
  refine ⟨ptr, hp, hl, ?_, ⟨by simp only [Layouts.E.byteSize]; omega, fun k hk => ?_⟩⟩
  · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
    · omega
    · have hb : b ∈ live := hz b (by rw [hbs]; simp)
      have hk := hc.block b hb
      have hal : 16 * cap ≤ alignSize (16 * cap) := by unfold alignSize alignUp minSize; omega
      refine ⟨by rw [← hba]; exact Nat.mod_eq_zero_of_dvd hk.2.1, .inr ⟨b, hb, nofun, by omega, ?_⟩⟩
      simp only [Hole.stop]; omega
  · exact (hel k hk (by omega)).1

end Rv64mc.ProofF.Keccak.NextWeights
