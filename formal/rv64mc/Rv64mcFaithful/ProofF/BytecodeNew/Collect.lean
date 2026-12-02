/-
  Rv64mcFaithful.ProofF.BytecodeNew.Collect

  **`group_by_word`'s `Filter` collect** in `Bytecode::new` (labels 327 to 393): the block's nonzero words with their
  positions, `(u64, u16)` pairs of 16 bytes, collected into a `Vec`. The definitions and lemmas the collect's proof
  (`Group/Collect.lean`) and the grouping loop read: the Model's pairs (`pairsOf`), the block's words outside the
  region's write set (`BlkAt`), the scan's states (`ScanInv`, `Found`, `AllZero`), a push's state (`PushSt`), the
  collect's frame (`Wc`) and entry (`CEntry`).

  ## Main definitions

  * `pairsOf`, `BlkAt`, `ScanInv`, `ScanKeep`, `Found`, `AllZero`, `PushSt`, `Wc`, `CEntry`

  ## Main results

  * `pairsOf_succ`, `pairsOf_all`, `pairsOf_zeros`, `arr_push`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Sort

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.StartsB (add_ofNat)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The pairs of the first `j` words: `group_by_word`'s `Filter` collect (`groupByWordRust`'s first line). -/
def pairsOf (ws : List Word) (j : Nat) : List (Word × BitVec 16) :=
  ((ws.take j).zipIdx.filter fun wp => wp.1 != 0).map fun wp => (wp.1, BitVec.ofNat 16 wp.2)

theorem pairsOf_succ {ws : List Word} {j : Nat} (hj : j < ws.length) :
    pairsOf ws (j + 1) = pairsOf ws j ++ if ws[j] = 0#64 then [] else [(ws[j], BitVec.ofNat 16 j)] := by
  unfold pairsOf
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.zipIdx_append,
    List.filter_append, List.map_append, List.length_take, Nat.min_eq_left (by omega)]
  by_cases h : ws[j] = 0#64 <;> simp [h]

theorem pairsOf_zero (ws : List Word) : pairsOf ws 0 = [] := by simp [pairsOf]

theorem pairsOf_all (ws : List Word) :
    pairsOf ws ws.length = (ws.zipIdx.filter fun wp => wp.1 != 0).map fun wp => (wp.1, BitVec.ofNat 16 wp.2) := by
  simp [pairsOf]

theorem pairsOf_length_le (ws : List Word) (j : Nat) : (pairsOf ws j).length ≤ j := by
  unfold pairsOf
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- **A block's words** `ws` at `base`, 8-aligned, in a window, outside the region's write set: the region reads
them from any memory its frame relates to the entry's. -/
structure BlkAt (env : EnvH) (sp : Word) (E : List Hole) (M0 : MachineState) (base : Word) (ws : List Word) :
    Prop where
  al : base.toNat % 8 = 0
  len : 0 < ws.length ∧ ws.length ≤ 16384
  fit : base.toNat + 8 * ws.length + 8 < 2 ^ 64
  win : ∀ k < ws.length, inWindow (base + BitVec.ofNat 64 (8 * k)) 8 = true
  val : ∀ k (hk : k < ws.length), M0.getMem (base + BitVec.ofNat 64 (8 * k)) = ws[k]
  prot : ∀ a : Word, base.toNat ≤ a.toNat → a.toNat < base.toNat + 8 * ws.length → ¬ Wr env sp E a

/-- A word of the block, in a memory the frame relates to the entry's. -/
theorem BlkAt.get {env : EnvH} {sp : Word} {E : List Hole} {M0 M : MachineState} {base : Word} {ws : List Word}
    (hb : BlkAt env sp E M0 base ws) (hF : FrameW (Wr env sp E) M0 M) {k : Nat} (hk : k < ws.length) :
    M.getMem (base + BitVec.ofNat 64 (8 * k)) = ws[k] := by
  have hfit := hb.fit
  have e : (base + BitVec.ofNat 64 (8 * k)).toNat = base.toNat + 8 * k := toNat_add_ofNat (by omega)
  rw [hF _ (hb.prot (base + BitVec.ofNat 64 (8 * k)) (by omega) (by omega))]
  exact hb.val k hk

/-- The scan for the first nonzero word's head (label 332): words below `f` zero. -/
def ScanInv (M0 : MachineState) (base : Word) (ws : List Word) (R0 : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x9 = R0 .x9 ∧ R .x19 = R0 .x19 ∧ R .x21 = R0 .x21 ∧ R .x24 = R0 .x24 ∧
    R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ M = M0 ∧
    ∃ f, f + k + 1 = ws.length ∧ (R .x18).toNat = base.toNat + 8 * (f + 1) ∧ R .x20 = BitVec.ofNat 64 f ∧
      R .x10 = BitVec.ofNat 64 (8 * (k + 1)) ∧ ∀ g < f, ws[g]? = some 0#64

/-- The scan's exits' registers: those kept from its entry. -/
def ScanKeep (R0 R : Reg → Word) : Prop :=
  R .x2 = R0 .x2 ∧ R .x9 = R0 .x9 ∧ R .x19 = R0 .x19 ∧ R .x24 = R0 .x24 ∧ R .x25 = R0 .x25 ∧ R .x26 = R0 .x26

/-- The first nonzero word found (label 345): word `f`, the words below it zero. -/
def Found (base : Word) (ws : List Word) (R0 : Reg → Word) (R : Reg → Word) : Prop :=
  ScanKeep R0 R ∧ ∃ f, ∃ hf : f < ws.length, R .x8 = ws[f] ∧ ws[f] ≠ 0#64 ∧
    (R .x18).toNat = base.toNat + 8 * (f + 1) ∧ R .x20 = BitVec.ofNat 64 f ∧ ∀ g < f, ws[g]? = some 0#64

/-- Every word zero (label 387, no pair, nothing allocated). -/
def AllZero (ws : List Word) (R0 : Reg → Word) (R : Reg → Word) : Prop :=
  ScanKeep R0 R ∧ R .x21 = 0#64 ∧ R .x27 = 0#64 ∧ ∀ g < ws.length, ws[g]? = some 0#64

/-- **A push on the buffer**: element `l.length` set to `x`, the store into the length slot apart. -/
theorem arr_push {M : MachineState} {N A Sa it w : Word} {h : BitVec 16} {l : List (Word × BitVec 16)}
    {x : Word × BitVec 16} (hE : ArrayAt 16 PairAt M N l) (hN8 : N.toNat % 8 = 0)
    (hNn : N.toNat + 16 * (l.length + 1) < 2 ^ 64) (eA : A.toNat = N.toNat + 16 * l.length)
    (hit : it = x.1) (hh : h = x.2) (hSa : Sa.toNat + 8 ≤ N.toNat ∨ N.toNat + 16 * (l.length + 1) ≤ Sa.toNat) :
    ArrayAt 16 PairAt (((M.setMem A it).setHalfword (A + 8#64) h).setMem Sa w) N (l ++ [x]) := by
  have eA8 : (A + 8#64).toNat = N.toNat + 16 * l.length + 8 := by rw [toNat_add_ofNat (by omega), eA]
  rw [setHalfword_al (by rw [eA8]; omega)]
  intro c hc
  rw [List.length_append, List.length_singleton] at hc
  have ea : (N + BitVec.ofNat 64 (16 * c)).toNat = N.toNat + 16 * c := toNat_add_ofNat (by omega)
  have ea8 : (N + BitVec.ofNat 64 (16 * c) + 8#64).toNat = N.toNat + 16 * c + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have a8 : (N + BitVec.ofNat 64 (16 * c) + 8#64).toNat % 8 = 0 := by rw [ea8]; omega
  by_cases e : c = l.length
  · subst e
    have hA : N + BitVec.ofNat 64 (16 * l.length) = A := BitVec.eq_of_toNat_eq (by rw [ea, eA])
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨?_, ?_⟩
    · rw [hA, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hit]
    · rw [← hh, hA]
      rw [hA] at a8
      simp only [MachineState.getHalfword, Rv64mc.Proof.Bytecode.CountingSortPairsB.align_self a8,
        Rv64mc.Proof.Bytecode.CountingSortPairsB.byteOffset_zero a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact Rv64mc.Proof.Bytecode.CountingSortPairsB.extract_replace0 _ h
  · have hcl : c < l.length := by omega
    rw [List.getElem_append_left hcl]
    obtain ⟨h1, h2⟩ := hE c hcl
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact h1
    · rw [← h2]
      simp only [MachineState.getHalfword, Rv64mc.Proof.Bytecode.CountingSortPairsB.align_self a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

theorem sub_dec (a b : Word) : a - (b + 18446744073709551615#64) = a - b + 1#64 := by
  rw [show (18446744073709551615#64 : BitVec 64) = -1#64 by decide]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  simp

theorem dec_ofNat (j : Nat) : BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j := by
  rw [← add_ofNat j 1, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide,
    BitVec.add_zero]

theorem trunc_ofNat (j : Nat) : BitVec.truncate 16 (BitVec.ofNat 64 j) = BitVec.ofNat 16 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- **A push's state** (label 368): word `j` nonzero in `s6`, the buffer with room for it. -/
def PushSt (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (base : Word) (ws : List Word)
    (R0 : Reg → Word) (j cap : Nat) (h : LHeap) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x19 = R0 .x19 ∧ R .x24 = R0 .x24 ∧ R .x26 = R0 .x26 ∧ (R .x25).toNat = base.toNat + 8 * ws.length ∧
    ∃ hj : j < ws.length, (R .x18).toNat = base.toNat + 8 * (j + 1) ∧
      R .x20 - R .x23 = BitVec.ofNat 64 (j + 1) ∧ R .x21 = BitVec.ofNat 64 (pairsOf ws j).length ∧
      R .x22 = ws[j] ∧ ws[j] ≠ 0#64 ∧
      M.getMem (sp + 176#64) = BitVec.ofNat 64 cap ∧ M.getMem (sp + 184#64) = R .x10 ∧
      M.getMem (sp + 192#64) = R .x21 ∧
      0 < (pairsOf ws j).length ∧ (pairsOf ws j).length < cap ∧ 4 ≤ cap ∧ cap ≤ 2 * (pairsOf ws j).length + 2 ∧
      AllocAt env.alloc M h (⟨(R .x10).toNat, alignSize (16 * cap)⟩ :: E) ∧
      ArrayAt 16 PairAt M (R .x10) (pairsOf ws j) ∧
      FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- The collect's frame: the region's, and the two words of the function's frame its exit stores. -/
def Wc (env : EnvH) (sp : Word) (E : List Hole) (a : Word) : Prop :=
  Wr env sp E a ∨ a = sp + 88#64 ∨ a = sp + 56#64

theorem pairsOf_zeros {ws : List Word} : ∀ f, (∀ g < f, ws[g]? = some 0#64) → pairsOf ws f = []
  | 0, _ => pairsOf_zero ws
  | f + 1, hz => by
    have hf : f < ws.length := by
      have := hz f (by omega); by_contra hn; rw [List.getElem?_eq_none (by omega)] at this; cases this
    rw [pairsOf_succ hf, pairsOf_zeros f fun g hg => hz g (by omega)]
    have := hz f (by omega)
    rw [List.getElem?_eq_getElem hf, Option.some.injEq] at this
    simp [this]

/-- **The collect's entry** (label 327): the block's words at `base` (in `s5`), their count `L` (in `a1`, `8 L` in
`s11`, the end in `s9`), the allocator's static in `s1`, `starts`' size in `s3`. -/
def CEntry (env : EnvH) (sp base : Word) (ws : List Word) (R : Reg → Word) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x19 = 2056#64 ∧ R .x21 = base ∧ R .x24 ≠ 0#64 ∧
    R .x11 = BitVec.ofNat 64 ws.length ∧ R .x27 = BitVec.ofNat 64 (8 * ws.length) ∧
    (R .x25).toNat = base.toNat + 8 * ws.length

end Rv64mc.ProofF.BytecodeNew
