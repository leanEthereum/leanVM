/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Store

  **Stores, copies and reads around an inlined allocation** (wave B1, moved from `Bus/Claim.lean` and
  `Bus/Shifted.lean`): what every proof that allocates a buffer, fills it and writes a result's header needs.

  ## Main definitions

  * `claimStores`: a `ColumnClaim`'s six stores; `vecHdr`: a `Vec`'s header, capacity, pointer, length

  ## Main results

  * `shl4`, `disj_head`: a shift's value; a new block apart from every block in use before it
  * `copy_pairs`, `copy_elems`: `memcpy`'s copy of limb pairs, or of a slice of `E`s, as its elements
  * `claimStores_keep`, `claimStores_frame`, `claimAt_claimStores`; `vecHdr_keep`, `vecAt_vecHdr`
  * `readAtH_keep`: a `ReadAtH` range as numbers, outside a scoped contract's write set
  * `alignSize_16`, `alignSize_32`, `alignSize_mul16`: block sizes
  * `hi_le_of_stops`, `heapW_of_mem`: the heap's top under the blocks' ends; a byte of a new block in a write set
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.Move
import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `(n <<< 4).toNat` is `16 n` below `2^60`. -/
theorem shl4 {n : Word} (h : n.toNat < 2 ^ 60) : (n <<< 4).toNat = 16 * n.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The copy's limb pairs**: after `memcpy(d, s, 16 n)` from 8-aligned `n` pairs of words, the copy holds them. -/
theorem copy_pairs {mS mD : MachineState} {d s : Word} {es : List (Word × Word)} (hd : d.toNat % 8 = 0)
    (hs : s.toNat % 8 = 0) (hdn : d.toNat + 16 * es.length < 2 ^ 64) (hsn : s.toNat + 16 * es.length < 2 ^ 64)
    (h : ∀ j, j < 16 * es.length → mD.getByte (d + BitVec.ofNat 64 j) = mS.getByte (s + BitVec.ofNat 64 j))
    (he : ∀ k (h : k < es.length), EAtH mS (s + BitVec.ofNat 64 (16 * k)) es[k]) :
    ∀ k (h : k < es.length), EAtH mD (d + BitVec.ofNat 64 (16 * k)) es[k] := by
  intro k hk
  obtain ⟨h0, h1⟩ := he k hk
  have w0 := getMem_copy (k := 2 * k) hd hs hdn hsn (by omega) h
  have w1 := getMem_copy (k := 2 * k + 1) hd hs hdn hsn (by omega) h
  have a0 : ∀ x : Word, x + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      x + BitVec.ofNat 64 (8 * (2 * k)) := fun x => by
    simp only [GenF.Layouts.E.c0, BitVec.add_zero]; congr 2; omega
  have a1 : ∀ x : Word, x + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1 =
      x + BitVec.ofNat 64 (8 * (2 * k + 1)) := fun x => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [GenF.Layouts.E.c1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_⟩
  · rw [a0, w0, ← a0]; exact h0
  · rw [a1, w1, ← a1]; exact h1

/-- **The copy's elements**: after `memcpy(d, s, 16 n)` from an 8-aligned slice of `E`s, the copy holds them. -/
theorem copy_elems {mS mD : MachineState} {d s : Word} {pt : List E} (hd : d.toNat % 8 = 0)
    (hs : s.toNat % 8 = 0) (hdn : d.toNat + 16 * pt.length < 2 ^ 64) (hsn : s.toNat + 16 * pt.length < 2 ^ 64)
    (h : ∀ j, j < 16 * pt.length → mD.getByte (d + BitVec.ofNat 64 j) = mS.getByte (s + BitVec.ofNat 64 j))
    (he : ∀ k (h : k < pt.length), EAtH mS (s + BitVec.ofNat 64 (16 * k)) (Model.limbs pt[k])) :
    ∀ k (h : k < pt.length), EAtH mD (d + BitVec.ofNat 64 (16 * k)) (Model.limbs pt[k]) := fun k hk => by
  have hl : (pt.map Model.limbs).length = pt.length := List.length_map ..
  have := copy_pairs (es := pt.map Model.limbs) hd hs (hl ▸ hdn) (hl ▸ hsn) (hl ▸ h)
    (fun k hk => by simp only [List.getElem_map]; exact he k (hl ▸ hk)) k (hl ▸ hk)
  simpa only [List.getElem_map] using this

/-- **The claim's six stores** at `a`: the point's `Vec` (`n`, `q`, `n`), the column, the value's limbs. -/
def claimStores (M : MachineState) (a n q c v0 v1 : Word) : MachineState :=
  (((((M.setMem a n).setMem (a + 8#64) q).setMem (a + 16#64) n).setMem (a + 24#64) c).setMem (a + 32#64) v0).setMem
    (a + 40#64) v1

/-- The stores write the 48 bytes from `a` only. -/
theorem claimStores_keep {M : MachineState} {a n q c v0 v1 y : Word} (ha : a.toNat + 48 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48)) : (claimStores M a n q c v0 v1).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 48 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 48 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold claimStores
  rw [MachineState.getMem_setMem_ne (ne 40 (by omega)), MachineState.getMem_setMem_ne (ne 32 (by omega)),
    MachineState.getMem_setMem_ne (ne 24 (by omega)), MachineState.getMem_setMem_ne (ne 16 (by omega)),
    MachineState.getMem_setMem_ne (ne 8 (by omega)),
    MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

/-- **The stores make the claim**: the point's `Vec` of `pt` at `q` (its buffer `BufH`, its elements in `M` apart from
the slot), the column `c`, the value `v`. -/
theorem claimAt_claimStores {M : MachineState} {a q c v0 v1 : Word} {pt : List E} {v : E} {bs : List Hole}
    (ha : a.toNat + 48 ≤ 2 ^ 64) (hlen : pt.length < 2 ^ 60) (hq : q.toNat + 16 * pt.length < 2 ^ 64)
    (hb : BufH q (16 * pt.length) bs)
    (hap : pt.length = 0 ∨ q.toNat + 16 * pt.length ≤ a.toNat ∨ a.toNat + 48 ≤ q.toNat)
    (he : ∀ k (h : k < pt.length), EAtH M (q + BitVec.ofNat 64 (16 * k)) (Model.limbs pt[k]))
    (hv : Model.limbs v = (v0, v1)) :
    ColumnClaimAtH (claimStores M a (BitVec.ofNat 64 pt.length) q c v0 v1) a ⟨c.toNat, pt, v⟩ bs := by
  have e : ∀ k : Nat, k < 48 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ j k : Nat, j < 48 → k < 48 → j ≠ k → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by have := congrArg BitVec.toNat h; rw [e j hj, e k hk] at this; omega
  have rd : ∀ k : Nat, k < 6 → ∀ w : Word, (claimStores M a (BitVec.ofNat 64 pt.length) q c v0 v1).getMem
      (a + BitVec.ofNat 64 (8 * k)) = w ↔
        w = [BitVec.ofNat 64 pt.length, q, BitVec.ofNat 64 pt.length, c, v0, v1][k]! :=
    fun k hk w => by
      unfold claimStores
      interval_cases k <;> simp [MachineState.getMem_setMem_ne, ne, eq_comm]
  have at8 : ∀ (j k : Nat), j + k < 48 → 8 * (j / 8 + k / 8) = j + k → j % 8 = 0 →
      a + BitVec.ofNat 64 j + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 * ((j + k) / 8)) := fun j k h h' _ => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lt (by rw [e j (by omega)]; omega), e j (by omega), e _ (by omega)]; omega
  have hk : ∀ k (h : k < pt.length), ¬ (a.toNat ≤ (q + BitVec.ofNat 64 (16 * k)).toNat + 8 ∧
      (q + BitVec.ofNat 64 (16 * k)).toNat < a.toNat + 48) := fun k h => by
    rw [toNat_add_lt (by omega)]; omega
  refine ⟨⟨pt.length, q, bs, List.replicate pt.length [], ?_, ?_, ?_, by simp, by omega, by omega, hb,
    by simp, fun k h _ => ⟨?_, by simp⟩, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [at8 0 0 (by omega) (by omega) rfl]; exact (rd 0 (by omega) _).2 rfl
  · rw [at8 0 8 (by omega) (by omega) rfl]; exact (rd 1 (by omega) _).2 rfl
  · simp only [List.length_map]; rw [at8 0 16 (by omega) (by omega) rfl]; exact (rd 2 (by omega) _).2 rfl
  · simp only [List.getElem_map]
    have hk' : k < pt.length := by simpa using h
    obtain ⟨h0, h1⟩ := he k hk'
    have hq' : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_lt (by omega)
    have hq8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = q.toNat + 16 * k + 8 := by
      rw [toNat_add_lt (by simp only [GenF.Layouts.E.c1]; omega), hq']
    refine ⟨?_, ?_⟩
    · rw [claimStores_keep ha (by simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [hq']; omega)]; exact h0
    · rw [claimStores_keep ha (by rw [hq8]; omega)]; exact h1
  · exact c.isLt
  · have := (rd 3 (by omega) c).2 (by simp)
    simpa using this
  · rw [hv, at8 32 0 (by omega) (by omega) rfl]; exact (rd 4 (by omega) v0).2 rfl
  · rw [hv, at8 32 8 (by omega) (by omega) rfl]; exact (rd 5 (by omega) v1).2 rfl

/-- **The claim's stores write only the slot.** -/
theorem claimStores_frame {M : MachineState} {a n q c v0 v1 : Word} (ha : a.toNat + 48 ≤ 2 ^ 64) :
    FrameW (fun y => a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 48) M (claimStores M a n q c v0 v1) :=
  fun _ hy => claimStores_keep ha hy

/-- A new block is apart from every block in use before it. -/
theorem disj_head {l : HoleList} {nb b : Hole} {live : List Hole} (hc : Canon l (nb :: live)) (hb : b ∈ live) :
    Disj nb b :=
  (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 b hb


/-- **The header's three stores** at `a`: capacity, pointer, length. -/
def vecHdr (M : MachineState) (a n q : Word) : MachineState :=
  ((M.setMem a n).setMem (a + 8#64) q).setMem (a + 16#64) n

/-- The header's stores write the 24 bytes from `a` only. -/
theorem vecHdr_keep {M : MachineState} {a n q y : Word} (ha : a.toNat + 24 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24)) : (vecHdr M a n q).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 24 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold vecHdr
  rw [MachineState.getMem_setMem_ne (ne 16 (by omega)), MachineState.getMem_setMem_ne (ne 8 (by omega)),
    MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

/-- **The header's stores make the `Vec<E>`**: `n` elements of `es` from `q` in `M` (outside the header), the buffer
`BufH`. -/
theorem vecAt_vecHdr {M : MachineState} {a q : Word} {es : List (Word × Word)} {bs : List Hole}
    (ha : a.toNat + 24 ≤ 2 ^ 64) (hlen : es.length < 2 ^ 60) (hq : q.toNat + 16 * es.length < 2 ^ 64)
    (hb : BufH q (16 * es.length) bs)
    (hap : es.length = 0 ∨ q.toNat + 16 * es.length ≤ a.toNat ∨ a.toNat + 24 ≤ q.toNat)
    (he : ∀ k (h : k < es.length), EAtH M (q + BitVec.ofNat 64 (16 * k)) es[k]) :
    EVecAtH (vecHdr M a (BitVec.ofNat 64 es.length) q) a es bs := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have r0 : (vecHdr M a (BitVec.ofNat 64 es.length) q).getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
      BitVec.ofNat 64 es.length := by
    unfold vecHdr; simp
  have r1 : (vecHdr M a (BitVec.ofNat 64 es.length) q).getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = q := by
    unfold vecHdr; simp [GenF.Layouts.Vec.ptr]
  have r2 : (vecHdr M a (BitVec.ofNat 64 es.length) q).getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) =
      BitVec.ofNat 64 es.length := by
    unfold vecHdr; simp [GenF.Layouts.Vec.len]
  refine ⟨es.length, q, bs, List.replicate es.length [], r0, r1, r2, le_refl _, by omega, by omega, hb,
    by simp, fun k h _ => ⟨?_, by simp⟩, by simp⟩
  obtain ⟨h0, h1⟩ := he k h
  have hq' : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_lt (by omega)
  have hq8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = q.toNat + 16 * k + 8 := by
    rw [toNat_add_lt (by simp only [GenF.Layouts.E.c1]; omega), hq']
  refine ⟨?_, ?_⟩
  · rw [vecHdr_keep ha (by simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [hq']; omega)]; exact h0
  · rw [vecHdr_keep ha (by rw [hq8]; omega)]; exact h1

/-- **What a callee reads at `ReadAtH`**: on the caller's stack or inside the heap, and outside the entry's write
set (the caller's stack is above it; a block in use is protected). -/
theorem readAtH_keep {env : EnvH} {live : List Hole} {g : LHeap} (hg : GhostOk env.alloc g live)
    {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat} (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat)
    (h : ReadAtH live (regs .x2) a n) :
    a.toNat % 8 = 0 ∧ (((regs .x2).toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat + n ≤ env.alloc.top)) ∧
    ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + n →
      ¬ HeapW env live [] (fun _ _ _ => False) regs m y := by
  have hly := env.layout
  have hst := env.stat_le_stack
  have hao := env.alloc_ok.2.2.1
  obtain ⟨h8, h | ⟨b, hb, h1, h2⟩⟩ := h
  · refine ⟨h8, .inl h, fun y hy1 hy2 hw => ?_⟩
    rcases hw with ⟨-, hw⟩ | hw | ⟨-, hw⟩ | ⟨-, hw, -⟩
    · omega
    · exact hw
    · omega
    · omega
  · have hk := hg.2.2.1.block b hb
    rw [hg.1, hg.2.1] at hk
    simp only [Hole.stop] at hk
    refine ⟨h8, .inr ⟨by omega, by omega⟩, fun y hy1 hy2 hw => ?_⟩
    rcases hw with ⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩
    · omega
    · exact hw
    · omega
    · exact hw ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- Two words of numbers below `2^64` are equal exactly when the numbers are. -/
theorem ofNat_eq {a n : Nat} (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 n ↔ a = n :=
  ⟨fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega, fun h => h ▸ rfl⟩

/-- `alignSize 16`. -/
theorem alignSize_16 : alignSize 16 = 16 := by decide

/-- `alignSize 32`. -/
theorem alignSize_32 : alignSize 32 = 32 := by decide

/-- `alignSize` of a positive multiple of `16`. -/
theorem alignSize_mul16 {d : Nat} (h : 0 < d) : alignSize (16 * d) = 16 * d := by
  unfold alignSize alignUp minSize
  rw [Nat.max_eq_left (by omega)]
  omega

/-- The heap's top at most `t` where every block in use ends by `t`. -/
theorem hi_le_of_stops {ae : AllocEnv} {g : LHeap} {lv : List Hole} (hg : GhostOk ae g lv) {b0 : Hole} (hb0 : b0 ∈ lv)
    {t : Nat} (h : ∀ b ∈ lv, b.stop ≤ t) : g.list.hi ≤ t := by
  have hk := hg.2.2.1.block b0 hb0
  have h0 := h b0 hb0
  simp only [Hole.stop] at hk h0
  by_cases ht : t ≤ g.list.top
  · exact hg.2.2.1.hi_le (by omega) ht h
  · have := hg.2.2.1.hi_le_top; omega

/-- **A byte of a block in use not among the entry's is free at the entry**, so neither stack nor transcript. -/
theorem heapW_of_mem {env : EnvH} {live lv : List Hole} {g : LHeap} (hg : GhostOk env.alloc g lv)
    {b : Hole} (hb : b ∈ lv) (hbl : b ∉ live) (hl : ∀ c ∈ live, c ∈ lv)
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {m : MachineState} {y : Word}
    (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) : HeapW env live [] Out regs m y := by
  have hk := hg.2.2.1.block b hb
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.stop] at hk
  exact HeapW.free (by omega) (by omega) fun c hc hm => hbl (by
    have := hg.2.2.1.eq_of_mem (List.mem_append_right _ (hl c hc)) (List.mem_append_right _ hb) hm
      (by simp only [Hole.Mem, Hole.stop]; omega)
    exact this ▸ hc)

end Rv64mc.ProofF.Shared
