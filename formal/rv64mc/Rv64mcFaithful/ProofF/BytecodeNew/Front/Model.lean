/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Model

  The model facts the outer loop of `Bytecode::new` and the whole function's composition need: the chunks
  (`chunksW_eq`, `blk_length`, `take_succ_blk`: block `i` has `min 16384 (len - 16384 i)` words), one more block in
  `blocksTE` (`blocksTE_snoc`, `blocksTE_none`), the whole trace from its parts (`newFullT_of`, `newFullT_none_head`,
  `newFullT_none_blk`), and the keep lemmas of a block's and the outer vector's representations (`ResAt.keep`,
  `BlockAtH.keep`, `BlocksAt.keep`).

  ## Main results

  * `chunksW_eq`, `nb_eq`, `blk_eq`, `blk_length`, `take_succ_blk`
  * `blocksTE_snoc`, `blocksTE_none`, `newFullT_of`, `newFullT_none_head`, `newFullT_none_blk`
  * `ResAt.keep`, `BlockAtH.keep`, `BlocksAt.keep`, `BlocksAt.snoc`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers
open Rv64mc.ProofF.BytecodeNew
open Rv64mc.Model

/-! ## The chunks -/

theorem chunksW_eq {α : Type} (S : Nat) (hS : 0 < S) :
    ∀ (n : Nat) (l : List α), l.length ≤ n →
      chunksW S l = (List.range ((l.length + S - 1) / S)).map fun j => (l.drop (S * j)).take S
  | 0, l, h => by
    have h0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst h0
    rw [chunksW, dite_eq_left (Or.inl rfl)]
    simp only [List.length_nil, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hS Nat.one_pos), List.range_zero,
      List.map_nil]
  | n + 1, l, h => by
    by_cases hl : l = []
    · subst hl
      rw [chunksW, dite_eq_left (Or.inl rfl)]
      simp only [List.length_nil, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hS Nat.one_pos), List.range_zero,
        List.map_nil]
    · have hL : 0 < l.length := List.length_pos_iff.mpr hl
      rw [chunksW, dite_eq_right (fun h' => h'.elim hl (by omega)),
        chunksW_eq S hS n (l.drop S) (by simp only [List.length_drop]; omega)]
      have e : (l.length + S - 1) / S = ((l.drop S).length + S - 1) / S + 1 := by
        simp only [List.length_drop]
        rw [Nat.div_eq_sub_div hS (by omega), show l.length + S - 1 - S = l.length - 1 by omega]
        rcases Nat.lt_or_ge l.length S with h1 | h1
        · rw [Nat.div_eq_of_lt (show l.length - 1 < S by omega),
            Nat.div_eq_of_lt (show l.length - S + S - 1 < S by omega)]
        · rw [show l.length - S + S - 1 = l.length - 1 by omega]
      rw [e, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, List.drop_drop]
      congr 2
      rw [Nat.mul_succ, Nat.add_comm]

/-- The number of blocks. -/
theorem nb_eq (ws : List Word) : (chunksW 16384 ws).length = (ws.length + 16383) / 16384 := by
  rw [chunksW_eq 16384 (by decide) ws.length ws le_rfl, List.length_map, List.length_range]
  rfl

/-- Block `i`, the words from `16384 i`. -/
theorem blk_eq (ws : List Word) {i : Nat} (h : i < (chunksW 16384 ws).length) :
    (chunksW 16384 ws)[i] = blk ws i ∧ blk ws i = (ws.drop (16384 * i)).take 16384 := by
  have e := chunksW_eq 16384 (by decide) ws.length ws le_rfl
  have hg : (chunksW 16384 ws)[i] = (ws.drop (16384 * i)).take 16384 := by simp only [e, List.getElem_map,
    List.getElem_range]
  refine ⟨?_, ?_⟩
  · rw [blk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  · rw [blk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, hg]

theorem blk_length (ws : List Word) {i : Nat} (h : i < (chunksW 16384 ws).length) :
    (blk ws i).length = min 16384 (ws.length - 16384 * i) := by
  rw [(blk_eq ws h).2, List.length_take, List.length_drop, Nat.min_comm]

theorem take_succ_blk (ws : List Word) {i : Nat} (h : i < (chunksW 16384 ws).length) :
    (chunksW 16384 ws).take (i + 1) = (chunksW 16384 ws).take i ++ [blk ws i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, (blk_eq ws h).1, Option.toList_some]

/-! ## The trace -/

/-- **One more block in the trace.** -/
theorem blocksTE_snoc {xs : List (List Word)} {b : List Word} {l₁ l l' : HoleList} {kb : List Hole} {pk pk' : Nat}
    {env' : Nat → Option Hole} (h : blocksTE xs l₁ = some (l, kb, pk))
    (hb : blockMembersT b l = some (l', env', pk')) :
    ∃ pk'', blocksTE (xs ++ [b]) l₁ = some (l', kb ++ keptOf env' (groupByWordRust b).length, pk'') := by
  have ha := blocksTE_append xs [b] l₁
  have hb1 : blocksTE [b] l = some (l', keptOf env' (groupByWordRust b).length ++ [], max pk' l'.hi) := by
    simp [blocksTE, hb]
  rw [h] at ha
  simp only [Option.bind_some, hb1, Option.map_some, List.append_nil] at ha
  rcases hr : blocksTE (xs ++ [b]) l₁ with _ | ⟨l'', kb'', pk''⟩
  · rw [hr] at ha; cases ha
  · rw [hr] at ha
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact ⟨pk'', rfl⟩

/-- **A failing block fails the trace.** -/
theorem blocksTE_none {xs ys : List (List Word)} {b : List Word} {l₁ l : HoleList} {kb : List Hole} {pk : Nat}
    (h : blocksTE xs l₁ = some (l, kb, pk)) (hb : blockMembersT b l = none) :
    blocksTE (xs ++ b :: ys) l₁ = none := by
  have ha := blocksTE_append xs (b :: ys) l₁
  rw [h] at ha
  simp only [Option.bind_some, blocksTE, hb, Option.bind_eq_bind, Option.bind_none, Option.map_none] at ha
  rcases hr : blocksTE (xs ++ b :: ys) l₁ with _ | r
  · rfl
  · rw [hr] at ha; cases ha

/-- **The whole trace** from the head's and the blocks'. -/
theorem newFullT_of {ws : List Word} {l₀ l₁ l : HoleList} {o : Hole} {kb : List Hole} {pk₀ pk : Nat}
    (hv : validEncodingRust ws = true) (hh : newHeadT ws l₀ = some (l₁, o, pk₀))
    (hb : blocksTE (chunksW 16384 ws) l₁ = some (l, kb, pk)) :
    newFullT ws l₀ = some (l, o :: kb, max pk₀ pk) := by
  rw [newFullT_valid hv, hh]; simp [hb]

theorem newFullT_none_head {ws : List Word} {l₀ : HoleList} (hv : validEncodingRust ws = true)
    (hh : newHeadT ws l₀ = none) : newFullT ws l₀ = none := by
  rw [newFullT_valid hv, hh]; rfl

theorem newFullT_none_blk {ws : List Word} {l₀ l₁ l : HoleList} {o : Hole} {kb : List Hole} {pk₀ pk : Nat}
    {i : Nat} (hv : validEncodingRust ws = true) (hi : i < (chunksW 16384 ws).length)
    (hh : newHeadT ws l₀ = some (l₁, o, pk₀))
    (hb : blocksTE ((chunksW 16384 ws).take i) l₁ = some (l, kb, pk)) (hn : blockMembersT (blk ws i) l = none) :
    newFullT ws l₀ = none := by
  rw [newFullT_valid hv, hh]
  have e : chunksW 16384 ws = (chunksW 16384 ws).take i ++ blk ws i :: (chunksW 16384 ws).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) (chunksW 16384 ws)]
    rw [take_succ_blk ws hi, List.append_assoc, List.singleton_append]
  simp only [Option.bind_some]
  rw [e, blocksTE_none hb hn]; rfl

/-! ## The representations kept -/

theorem ResAt.keep {M M' : MachineState} {q : Word} {ms : List (Word × List (BitVec 16))} {bs : List Hole}
    (h : ResAt M q ms bs) (hb : ∀ b ∈ bs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64)
    (hk : ∀ y : Word, (∃ b ∈ bs, b.Mem y.toNat) → M'.getMem y = M.getMem y) : ResAt M' q ms bs := by
  rcases h with h | ⟨r, pbs, rfl, hq, hr, hR⟩
  · exact .inl h
  refine .inr ⟨r, pbs, rfl, hq, hr, hR.keep (fun b hb' => ⟨(hb b (List.mem_cons_of_mem _ hb')).1,
    (hb b (List.mem_cons_of_mem _ hb')).2⟩) fun y hy => hk y ?_⟩
  rcases hy with ⟨h1, h2⟩ | ⟨b, hb', hm⟩
  · have : 32 * ms.length ≤ r.size := by
      rw [hr]; unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    exact ⟨r, List.mem_cons_self .., by simp only [Hole.Mem, Hole.stop]; omega⟩
  · exact ⟨b, List.mem_cons_of_mem _ hb', hm⟩

theorem BlockAtH.keep {M M' : MachineState} {a : Word} {ms : List (Word × List (BitVec 16))} {bs : List Hole}
    (h : BlockAtH M a ms bs) (hb : ∀ b ∈ bs, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64)
    (h0 : M'.getMem a = M.getMem a) (h8 : M'.getMem (a + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (a + 16#64) = M.getMem (a + 16#64))
    (hk : ∀ y : Word, (∃ b ∈ bs, b.Mem y.toNat) → M'.getMem y = M.getMem y) : BlockAtH M' a ms bs := by
  obtain ⟨e0, e16, hr⟩ := h
  exact ⟨h0.trans e0, h16.trans e16, by rw [h8]; exact ResAt.keep hr hb hk⟩

theorem BlocksAt.keep {M M' : MachineState} {bp : Word} {blocks : List (List (Word × List (BitVec 16)))}
    {bbs : List (List Hole)} (h : BlocksAt M bp blocks bbs)
    (hb : ∀ b ∈ bbs.flatten, b.addr % 8 = 0 ∧ b.addr < 2 ^ 64)
    (hh : ∀ j < blocks.length, ∀ c ∈ [0, 8, 16],
      M'.getMem (bp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c) =
        M.getMem (bp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c))
    (hk : ∀ y : Word, (∃ b ∈ bbs.flatten, b.Mem y.toNat) → M'.getMem y = M.getMem y) :
    BlocksAt M' bp blocks bbs := by
  obtain ⟨hl, hB⟩ := h
  refine ⟨hl, fun j hj hj' => BlockAtH.keep (hB j hj hj')
    (fun b hb' => hb b (List.mem_flatten.2 ⟨_, List.getElem_mem hj', hb'⟩)) ?_ (hh j hj 8 (by simp))
    (hh j hj 16 (by simp)) fun y ⟨b, hb', hm⟩ => hk y ⟨b,
    List.mem_flatten.2 ⟨_, List.getElem_mem hj', hb'⟩, hm⟩⟩
  have := hh j hj 0 (by simp)
  simpa using this

/-- **One more header** at the end of the outer vector. -/
theorem BlocksAt.snoc {M : MachineState} {bp : Word} {blocks : List (List (Word × List (BitVec 16)))}
    {bbs : List (List Hole)} {ms : List (Word × List (BitVec 16))} {b : List Hole} (h : BlocksAt M bp blocks bbs)
    (hn : BlockAtH M (bp + BitVec.ofNat 64 (24 * blocks.length)) ms b) :
    BlocksAt M bp (blocks ++ [ms]) (bbs ++ [b]) := by
  obtain ⟨hl, hB⟩ := h
  refine ⟨by simp [hl], fun j hj hj' => ?_⟩
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j blocks.length with h1 | h1
  · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
    exact hB j h1 (by omega)
  · have hj1 : j = blocks.length := by omega
    subst hj1
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa [hl] using hn

/-- A block's result has its groups' count. -/
theorem blockMembersRust_length (b : List Word) : (blockMembersRust b).length = (groupByWordRust b).length :=
  (blockMembersRust_perm b).length_eq

end Rv64mc.ProofF.BytecodeNew.Front
