/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.Defs

  What package P-B (`group_by_word` in `Bytecode::new`, labels 327 to 576: the `Filter` collect, the eight passes,
  the grouping loop and the drop of the pairs) shares between its modules: the model's lemmas on the block's trace
  (`opsC`, `opsS`, `groupOpsP`, `opsF` of `Heap.BlockMembers.NewT`), the block's words as the pilot's `BlkAt`, and the
  internal cut points.

  **The trace.** Each cut names the allocator's state as `run` of a prefix of the block's trace from the block's
  entry list `h₀.list`: `opsC n` after `n` pairs collected (`CTr`), then `opsS m`, then `groupOpsP` of the sorted
  pairs grouped so far (`GSt`). A prefix that fails fails the whole region's trace (`run_app_none`), which is the
  region's exact stop.

  **The grouping loop's state** (`GSt`, label 518 for `t < m`, label 562 for `t = m`): the groups so far in
  `members` (at `q`, capacity `memCap`), each group's capacity `posCap` of its length (so the machine's
  `len == cap` is the model's `groupOp1` test), the blocks in use the pairs, `members`' buffer, the groups' position
  buffers and the caller's `E`, exactly as `run` names them.

  ## Main definitions

  * `CTr`, `HdC`, `GSt`, `Slots`

  ## Main results

  * `pushOps_snocC`, `opsC_prefix`, `run_app_some`, `run_app_none`, `run_pushOps_keys`, `groupOpsPAux_app`
  * `counts_sum`, `sortedPairs_length`, `wordPairs_length`, `pairsOf_wordPairs`, `passes_sorted`
  * `blk_length`, `blk_getElem`, `blkAt_of_inputAt`, `slots_keep`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Collect
import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Model (groupStep groupByWordRust wordPairs chunksW)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)

/-! ## The model: the collect's trace -/

/-- The capacity after `n` pushes from length `len` and capacity `c`. -/
def capC : Nat → Nat → Nat → Nat
  | _, c, 0 => c
  | len, c, n + 1 => capC (len + 1) (if len = c then newCap c else c) n

theorem pushOps_snocC (k esz al : Nat) : ∀ (n len c : Nat),
    pushOps k esz al len c (n + 1) = pushOps k esz al len c n ++
      (if len + n = capC len c n then [.grow k (esz * newCap (capC len c n)) al] else [])
  | 0, len, c => by simp [pushOps, capC]
  | n + 1, len, c => by
    rw [show pushOps k esz al len c (n + 1 + 1) = if len = c then .grow k (esz * newCap c) al ::
          pushOps k esz al (len + 1) (newCap c) (n + 1) else pushOps k esz al (len + 1) c (n + 1) from rfl,
        show pushOps k esz al len c (n + 1) = if len = c then .grow k (esz * newCap c) al ::
          pushOps k esz al (len + 1) (newCap c) n else pushOps k esz al (len + 1) c n from rfl]
    simp only [capC]
    by_cases h : len = c
    · simp only [h, ite_true, List.cons_append]
      rw [pushOps_snocC k esz al n (c + 1), show c + 1 + n = c + (n + 1) by omega]
    · simp only [h, ite_false]
      rw [pushOps_snocC k esz al n (len + 1), show len + 1 + n = len + (n + 1) by omega]

theorem capC_memCap : ∀ n j, capC j (memCap j) n = memCap (j + n)
  | 0, j => rfl
  | n + 1, j => by
    simp only [capC]
    rw [show (if j = memCap j then newCap (memCap j) else memCap j) = memCap (j + 1) from rfl, capC_memCap n,
      show j + 1 + n = j + (n + 1) by omega]

/-- **The collect's trace one pair further**: a growth where the buffer of `memCap n` pairs is full. -/
theorem opsC_succ (n : Nat) :
    opsC (n + 1) = opsC n ++ (if n = memCap n then [.grow kPairs (16 * newCap (memCap n)) 8] else []) := by
  unfold opsC
  have := capC_memCap n 0
  simp only [Nat.zero_add, show memCap 0 = 0 from rfl] at this
  rw [pushOps_snocC, this, Nat.zero_add]

theorem opsC_prefix : ∀ {a b : Nat}, a ≤ b → ∃ r, opsC b = opsC a ++ r
  | a, b, h => by
    induction b with
    | zero => exact ⟨[], by rw [show a = 0 by omega]; simp⟩
    | succ b ih =>
      rcases Nat.lt_or_ge b a with h' | h'
      · exact ⟨[], by rw [show a = b + 1 by omega]; simp⟩
      · obtain ⟨r, hr⟩ := ih h'
        exact ⟨r ++ _, by rw [opsC_succ, hr, List.append_assoc]⟩

theorem memCap_ge : ∀ n, n ≤ memCap n
  | 0 => le_rfl
  | n + 1 => by
    have := memCap_ge n
    show n + 1 ≤ if n = memCap n then newCap (memCap n) else memCap n
    split_ifs with h <;> unfold newCap at * <;> omega

theorem memCap_le : ∀ n, memCap n ≤ 2 * n + 2
  | 0 => by simp [memCap]
  | n + 1 => by
    have := memCap_le n
    have := memCap_ge n
    show (if n = memCap n then newCap (memCap n) else memCap n) ≤ 2 * (n + 1) + 2
    split_ifs with h <;> unfold newCap at * <;> omega

theorem memCap_pos {n : Nat} (h : 0 < n) : 4 ≤ memCap n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    have := ih (by omega)
    show 4 ≤ if n + 1 = memCap (n + 1) then newCap (memCap (n + 1)) else memCap (n + 1)
    split_ifs <;> (try simp only [newCap]) <;> omega

theorem posCap_ge : ∀ n, n ≤ posCap n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    have := posCap_ge (n + 1)
    show n + 2 ≤ if n + 1 = posCap (n + 1) then newCap (posCap (n + 1)) else posCap (n + 1)
    split_ifs with h <;> unfold newCap at * <;> omega

theorem posCap_le : ∀ n, posCap n ≤ 2 * n + 2
  | 0 => by simp [posCap]
  | 1 => by simp [posCap]
  | n + 2 => by
    have := posCap_le (n + 1)
    have := posCap_ge (n + 1)
    show (if n + 1 = posCap (n + 1) then newCap (posCap (n + 1)) else posCap (n + 1)) ≤ 2 * (n + 2) + 2
    split_ifs with h <;> unfold newCap at * <;> omega

/-! ## The model: `run` over `++` -/

theorem run_app_some {A B : List Op} {l l₁ l₂ : HoleList} {e e₁ e₂ : Nat → Option Hole} {pk₁ pk₂ : Nat}
    (h₁ : run A l e = some (l₁, e₁, pk₁)) (h₂ : run B l₁ e₁ = some (l₂, e₂, pk₂)) :
    ∃ pk, run (A ++ B) l e = some (l₂, e₂, pk) := by
  have := run_append A B l e
  rw [h₁, Option.bind_some, h₂] at this
  rcases h : run (A ++ B) l e with _ | ⟨l', e', pk⟩
  · rw [h] at this; cases this
  · rw [h] at this
    simp only [Option.map_some, projR, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨pk, by rw [this.1, this.2]⟩

theorem run_app_none {A B : List Op} {l l₁ : HoleList} {e e₁ : Nat → Option Hole} {pk₁ : Nat}
    (h₁ : run A l e = some (l₁, e₁, pk₁)) (h₂ : run B l₁ e₁ = none) : run (A ++ B) l e = none := by
  have := run_append A B l e
  rw [h₁, Option.bind_some, h₂] at this
  simpa using this

theorem run_app_left {A B : List Op} {l : HoleList} {e : Nat → Option Hole} {r : HoleList × (Nat → Option Hole) × Nat}
    (h : run (A ++ B) l e = some r) : ∃ r', run A l e = some r' := by
  rcases h' : run A l e with _ | r'
  · rw [run_append_none B h'] at h; cases h
  · exact ⟨r', rfl⟩

/-- **The keys a push trace leaves alone**: every key but the vector's own. -/
theorem run_pushOps_keys {k esz al : Nat} :
    ∀ (n len c : Nat) (l : HoleList) (e : Nat → Option Hole) (l' : HoleList) (e' : Nat → Option Hole) (pk : Nat),
      run (pushOps k esz al len c n) l e = some (l', e', pk) → ∀ k', k' ≠ k → e' k' = e k'
  | 0, len, c, l, e, l', e', pk, h, k', hk => by
    simp only [pushOps, run, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
  | n + 1, len, c, l, e, l', e', pk, h, k', hk => by
    unfold pushOps at h
    split_ifs at h
    · simp only [run, Option.bind_eq_bind] at h
      rcases ha : l.allocate (esz * newCap c) al with _ | ⟨p, t, l₁⟩
      · rw [ha] at h; cases h
      rw [ha, Option.bind_some] at h
      rcases hf : freeK l₁ e k with _ | l₂
      · rw [hf] at h; cases h
      rw [hf, Option.bind_some] at h
      rcases hr : run (pushOps k esz al (len + 1) (newCap c) n) l₂ (Function.update e k (some ⟨p, t⟩)) with
        _ | ⟨l₃, e₃, m₃⟩
      · rw [hr] at h; cases h
      rw [hr] at h
      simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1, run_pushOps_keys n _ _ _ _ _ _ _ hr k' hk, Function.update_of_ne hk]
    · exact run_pushOps_keys n _ _ _ _ _ _ _ h k' hk

/-! ## The model: the grouping trace -/

theorem groupOpsPAux_app : ∀ (ms : List (Word × List (BitVec 16))) (a b : List (Word × BitVec 16)),
    groupOpsPAux ms (a ++ b) = groupOpsPAux ms a ++ groupOpsPAux (a.foldl groupStep ms) b
  | ms, [], b => by simp [groupOpsPAux]
  | ms, p :: a, b => by
    simp only [List.cons_append, groupOpsPAux, List.foldl_cons, List.append_assoc, groupOpsPAux_app]

/-- **A prefix of the pairs gives a prefix of the grouping trace.** -/
theorem groupOpsP_take (ps : List (Word × BitVec 16)) (t : Nat) :
    ∃ r, groupOpsP ps = groupOpsP (ps.take t) ++ r := by
  refine ⟨groupOpsPAux ((ps.take t).foldl groupStep []) (ps.drop t), ?_⟩
  conv_lhs => rw [← List.take_append_drop t ps]
  exact groupOpsPAux_app [] _ _

theorem sortedPairs_length (b : List Word) : (sortedPairs b).length = (wordPairs b).length :=
  (Rv64mc.Model.sortPasses_perm _ _).length_eq

/-- **The groups' position counts add up to the pairs.** -/
theorem counts_sum (b : List Word) : (counts b).sum = (sortedPairs b).length := by
  have h := Rv64mc.Model.pairsOf_foldl_groupStep (sortedPairs b) []
  rw [← groupByWordRust_eq] at h
  have hl : (Rv64mc.Model.pairsOf (groupByWordRust b)).length = (counts b).sum := by
    unfold counts
    generalize groupByWordRust b = ms
    induction ms with
    | nil => rfl
    | cons g ms ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      show (g.2.map _ ++ Rv64mc.Model.pairsOf ms).length = _
      simp
  rw [← hl, h]
  simp [Rv64mc.Model.pairsOf]

theorem wordPairs_length (b : List Word) : (wordPairs b).length = b.countP (· != 0) := by
  unfold wordPairs
  rw [List.length_map, List.countP_eq_length_filter]
  induction b using List.reverseRecOn with
  | nil => rfl
  | append_singleton b x ih =>
    rw [List.zipIdx_append, List.filter_append, List.filter_append, List.length_append, List.length_append, ih]
    simp only [List.zipIdx_singleton, List.filter_cons, List.filter_nil]
    split_ifs <;> simp_all

/-- The pilot's pairs of a whole block are the Model's `wordPairs`. -/
theorem pairsOf_wordPairs (b : List Word) : pairsOf b b.length = wordPairs b := by
  rw [pairsOf_all]; rfl

/-- The pilot's eight passes from the block's pairs are the Model's sorted pairs. -/
theorem passes_sorted (b : List Word) : passes (pairsOf b b.length) 0 8 = sortedPairs b := by
  rw [pairsOf_wordPairs]; rfl

theorem foldl_groupStep_ne : ∀ (ps : List (Word × BitVec 16)) (ms : List (Word × List (BitVec 16))),
    (∀ g ∈ ms, g.2 ≠ []) → ∀ g ∈ ps.foldl groupStep ms, g.2 ≠ []
  | [], _, h => h
  | p :: ps, ms, h => foldl_groupStep_ne ps _ (groupStep_ne_nil ms p h)

theorem counts_nil {b : List Word} (h : b.countP (· != 0) = 0) : counts b = [] := by
  have h1 := counts_sum b
  rw [sortedPairs_length, wordPairs_length, h] at h1
  have h2 : (groupByWordRust b).length = (counts b).length := by simp [counts]
  have hall : ∀ g ∈ groupByWordRust b, g.2 ≠ [] := by
    rw [groupByWordRust_eq]; exact foldl_groupStep_ne _ [] (by simp)
  rcases hc : counts b with _ | ⟨c, cs⟩
  · rfl
  · exfalso
    have hg : groupByWordRust b ≠ [] := fun e => by simp [counts, e] at hc
    obtain ⟨g, hg'⟩ := List.exists_mem_of_ne_nil _ hg
    have := hall g hg'
    have hsum : g.2.length ≤ (counts b).sum := by
      unfold counts
      exact List.le_sum_of_mem (List.mem_map_of_mem hg')
    rw [h1] at hsum
    exact this (List.length_eq_zero_iff.mp (by omega))

/-! ## The blocks -/

theorem chunksW_map {α : Type} (S : Nat) (hS : 0 < S) :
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
        chunksW_map S hS n (l.drop S) (by simp only [List.length_drop]; omega)]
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

theorem nb_eq (ws : List Word) : (chunksW 16384 ws).length = (ws.length + 16383) / 16384 := by
  rw [chunksW_map 16384 (by decide) ws.length ws le_rfl, List.length_map, List.length_range]
  congr 1

theorem blk_eq {ws : List Word} {ib : Nat} (hi : ib < (chunksW 16384 ws).length) :
    blk ws ib = (ws.drop (16384 * ib)).take 16384 := by
  unfold blk
  rw [List.getD_eq_getElem _ _ hi]
  simp only [chunksW_map 16384 (by decide) ws.length ws le_rfl, List.getElem_map, List.getElem_range]

theorem blk_length {ws : List Word} {ib : Nat} (hi : ib < (chunksW 16384 ws).length) :
    (blk ws ib).length = min 16384 (ws.length - 16384 * ib) := by
  rw [blk_eq hi]; simp

theorem blk_pos {ws : List Word} {ib : Nat} (hi : ib < (chunksW 16384 ws).length) :
    0 < (blk ws ib).length ∧ (blk ws ib).length ≤ 16384 ∧ 16384 * ib + (blk ws ib).length ≤ ws.length := by
  rw [blk_length hi]; rw [nb_eq] at hi; omega

theorem blk_getElem {ws : List Word} {ib k : Nat} (hi : ib < (chunksW 16384 ws).length)
    (hk : k < (blk ws ib).length) :
    (blk ws ib)[k] = ws[16384 * ib + k]'(by have := blk_pos hi; omega) := by
  simp only [blk_eq hi, List.getElem_take, List.getElem_drop]

/-- The pilot's write set within the function's. -/
theorem wr_wrN {env : EnvH} {sp : Word} {E : List Hole} {a : Word} (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (h : Wr env sp E a) : WrN env sp E a := by
  rcases h with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl ⟨by omega, h.2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- The collect's write set within the function's. -/
theorem wc_wrN {env : EnvH} {sp : Word} {E : List Hole} {a : Word} (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp.toNat + 0xc8 < 2 ^ 64) (h : Wc env sp E a) : WrN env sp E a := by
  rcases h with h | rfl | rfl
  · exact wr_wrN hsl h
  · exact .inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  · exact .inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩

/-- **Block `ib`'s words** as the pilot's `BlkAt`, from the function's words. -/
theorem blkAt_of_inputAt {env : EnvH} {sp : Word} {E : List Hole} {M : MachineState} {base : Word}
    {ws : List Word} {ib : Nat} (h : InputAt env sp E M base ws) (hi : ib < (chunksW 16384 ws).length)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) :
    BlkAt env sp E M (baseAt base ib) (blk ws ib) := by
  obtain ⟨hL0, hL1, hL2⟩ := blk_pos hi
  have hfit := h.fit
  have hal := h.al
  have eb : (baseAt base ib).toNat = base.toNat + 8 * (16384 * ib) := by
    unfold baseAt; rw [toNat_add_ofNat (by omega)]; ring_nf
  have ek : ∀ k, k < (blk ws ib).length →
      baseAt base ib + BitVec.ofNat 64 (8 * k) = base + BitVec.ofNat 64 (8 * (16384 * ib + k)) := fun k hk =>
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eb, toNat_add_ofNat (by omega)]; ring)
  refine ⟨by rw [eb]; omega, ⟨hL0, hL1⟩, by rw [eb]; omega, fun k hk => ?_, fun k hk => ?_, fun a h1 h2 hw => ?_⟩
  · rw [ek k hk]; exact h.win _ (by omega)
  · rw [ek k hk, blk_getElem hi hk]; exact h.val _ _
  · rw [eb] at h1 h2; exact h.prot a (by omega) (by omega) (wr_wrN hsl hw)

/-! ## The fixed slots -/

/-- The function's fixed slots and the outer loop's, from label 391 on. -/
def Slots (sp res base bp : Word) (ws : List Word) (ib : Nat) (M : MachineState) : Prop :=
  Fr sp res ws bp M ∧ LoopSlots2 sp base ws ib M

/-- **The slots are kept** where the frame's doublewords below `sp + 0x80` are. -/
theorem slots_keep {sp res base bp : Word} {ws : List Word} {ib : Nat} {M M' : MachineState}
    (h : Slots sp res base bp ws ib M) (hal : sp.toNat % 8 = 0) (hsp : sp.toNat + 0x80 < 2 ^ 64)
    (hk : ∀ o, o < 0x80 → M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o)) :
    Slots sp res base bp ws ib M' := by
  obtain ⟨hF, ⟨h40, h30, h50⟩, h38, h58⟩ := h
  refine ⟨hF.keep hal hsp fun o ho => hk o ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  · rw [← h40]; exact hk 0x40 (by norm_num)
  · rw [← h30]; exact hk 0x30 (by norm_num)
  · rw [← h50]; exact hk 0x50 (by norm_num)
  · rw [← h38]; exact hk 0x38 (by norm_num)
  · rw [← h58]; exact hk 0x58 (by norm_num)

/-- The doublewords below `sp + 0x80` are kept by a frame that misses them. -/
theorem keep_low {W : Word → Prop} {M M' : MachineState} {sp : Word} (hf : FrameW W M M')
    (hsp : sp.toNat + 0x80 < 2 ^ 64) (hW : ∀ a, W a → ¬ (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x80)) :
    ∀ o, o < 0x80 → M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o) :=
  fun o ho => hf _ fun hw => hW _ hw (by rw [toNat_add_ofNat (by omega)]; omega)

/-! ## The cut points between the collect and the sort -/

/-- **The collect's trace after `n` pairs**: `opsC n` from the block's entry list, the pairs' buffer
`⟨P, alignSize (16 c)⟩` (capacity `c = memCap n`) its only key. -/
def CTr (h₀ : LHeap) (n c P : Nat) (h : LHeap) : Prop :=
  c = memCap n ∧ ∃ e pk, run (opsC n) h₀.list (fun _ => none) = some (h.list, e, pk) ∧
    e kPairs = some ⟨P, alignSize (16 * c)⟩ ∧ ∀ k, k ≠ kPairs → e k = none

/-- **The collect's exit to the sort** (label 398, a block with a nonzero word): the pilot's `Hd` for pass 0 on the
block's pairs, the trace `opsC m` (`CTr`), the slots, the words, the frame since the block's entry `M0`. -/
def HdC (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (c : Nat) (h : LHeap) (R : Reg → Word) (M : MachineState) : Prop :=
  Hd env sp M E (pairsOf (blk ws ib) (blk ws ib).length) 0 c h R M ∧
    CTr h₀ (pairsOf (blk ws ib) (blk ws ib).length).length c (R .x22).toNat h ∧
    Slots sp res base bp ws ib M ∧ InputAt env sp E M base ws ∧ FrameW (WrN env sp E) M0 M ∧ M.code = M0.code

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.opsC_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.opsC_succ

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.run_app_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.run_app_some

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.run_pushOps_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.run_pushOps_keys

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.groupOpsP_take' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.groupOpsP_take

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.counts_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.counts_sum

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.counts_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.counts_nil

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.blkAt_of_inputAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.blkAt_of_inputAt

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.slots_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.Grp.slots_keep
