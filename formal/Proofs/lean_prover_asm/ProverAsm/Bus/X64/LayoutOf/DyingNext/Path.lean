module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Inv

/-!
# `dying_next`: the path in the entry's memory

The precondition's front (`Sit`) gives the live shape at the entry (`sit_pre`); the path's nodes
are live blocks, each once, at different addresses, at most `2^64` of them (`path_facts`); each
node's links are at its address (`chain_get`, `step_head`); the blocks not freed read as at the
entry (`keep_usize`, `keep_word`); after a step the live blocks are those not climbed (`next_live`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

/-! ## Links along a list -/

/-- **A node's links in a chain**: its parent the next node, at the edge the path takes from it; the
last node's parent `par`; an edge at most the key count; each node above the first internal. -/
theorem chain_get {d : DataMem} : ∀ {par : Option (BitVec 64 × Nat)} {L : List Step},
    Chain d par L → ∀ j (hj : j < L.length),
    HeadAt d (if h : j + 1 < L.length then some (L[j + 1].addr, L[j + 1].idx) else par)
      L[j].addr L[j].len ∧ L[j].idx ≤ L[j].len ∧ ∀ h : j + 1 < L.length, L[j + 1].size = 640
  | _, [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | _, [s], hc, 0, _ => by simpa [Chain] using hc
  | _, [_], _, j + 1, hj => by simp at hj
  | _, s :: s' :: t, hc, 0, _ => by
    obtain ⟨h1, h2, h3, -⟩ := hc
    simpa using ⟨h1, h2, h3⟩
  | par, s :: s' :: t, hc, j + 1, hj => by
    have := chain_get hc.2.2.2 j (by simpa using hj)
    simpa using this

theorem stepAt_eq {n : Node} {k j : Nat} (hj : j < (path n k).length) :
    stepAt n k j = (path n k)[j] := by
  unfold stepAt; simp [List.getD_eq_getElem?_getD, hj]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {n : Node} {h k : Nat}

/-! ## The precondition's tree -/

/-- **The front at the entry**: the live shape, the live blocks, the length. -/
theorem sit_pre (hpre : DyingNextPre rt S σ0 fr m0) (hs : Sit fr n h k) :
    FrontAt m0.dmem h none n k ∧ fr.blocks = restBlocks n k ∧ k ≤ count n ∧
      UsizeAt m0.dmem (off (reg m0 .rsi) 64) (count n - k) ∧ UsizeAt m0.dmem (reg m0 .rsi) 1 := by
  obtain ⟨-, -, -, hit, -⟩ := pre_parts hpre
  rcases hs with rfl | ⟨rfl, rfl⟩
  · obtain ⟨hk, h1, -, -, -, h64, hF⟩ := hit
    exact ⟨hF, rfl, hk, h64, h1⟩
  · obtain ⟨h1, -, -, -, h64, hF⟩ := hit
    exact ⟨hF, rfl, Nat.zero_le _, by simpa using h64, h1⟩

/-- **The path's nodes**: live blocks, pairwise apart, each once, at different addresses, at most
`2^64`; `h + 1` of them, the leaf the front edge's, its links a chain to the root. -/
theorem path_facts (hpre : DyingNextPre rt S σ0 fr m0) (hs : Sit fr n h k) :
    (∀ x ∈ path n k, x.blk ∈ fr.blocks) ∧ PwApart ((path n k).map Step.blk) ∧
      ((path n k).map Step.blk).Nodup ∧ (path n k).length ≤ 2 ^ 64 ∧
      Chain m0.dmem none (path n k) ∧ (path n k).length = h + 1 ∧
      (path n k).head?.map (fun s ↦ (s.addr, s.idx, s.size)) =
        some ((frontEdge n k).1, (frontEdge n k).2, 544) := by
  obtain ⟨hF, hbs, -⟩ := sit_pre hpre hs
  have hsub := pathBlocks_subperm n k
  rw [pathBlocks_eq, ← hbs] at hsub
  have hpw : PwApart ((path n k).map Step.blk) := PwApart.subperm hsub (blk_apart hpre)
  have hpos : ∀ b ∈ (path n k).map Step.blk, 0 < b.2 := fun b hb =>
    restBlocks_pos n k b (hbs ▸ hsub.subset hb)
  obtain ⟨hc, hl, hh, -⟩ := path_chain n h k none hF
  refine ⟨fun x hx => hsub.subset (List.mem_map_of_mem hx), hpw, nodup_of_apart hpw hpos, ?_, hc,
    hl, hh⟩
  simpa using length_le hpw hpos

/-- Two of the path's nodes at the same address are the same. -/
theorem path_inj (hpre : DyingNextPre rt S σ0 fr m0) (hs : Sit fr n h k) {i j : Nat}
    (hi : i < (path n k).length) (hj : j < (path n k).length)
    (he : (stepAt n k i).addr = (stepAt n k j).addr) : i = j := by
  obtain ⟨-, hpw, -, -⟩ := path_facts hpre hs
  have hpos : ∀ b ∈ (path n k).map Step.blk, 0 < b.2 := fun b hb => by
    obtain ⟨-, hbs, -⟩ := sit_pre hpre hs
    have := (pathBlocks_subperm n k).subset (pathBlocks_eq n k ▸ hb)
    exact restBlocks_pos n k b this
  refine fst_inj hpw hpos (i := i) (j := j) (by simpa using hi) (by simpa using hj) ?_
  rw [stepAt_eq hi, stepAt_eq hj] at he
  simpa [Step.blk] using he

/-- **The `j`th node's links**: its parent the next node (or none, at the root), its key count
and edge. -/
theorem step_head (hpre : DyingNextPre rt S σ0 fr m0) (hs : Sit fr n h k) {j : Nat}
    (hj : j < (path n k).length) :
    HeadAt m0.dmem (if j + 1 < (path n k).length then
        some ((stepAt n k (j + 1)).addr, (stepAt n k (j + 1)).idx) else none)
      (stepAt n k j).addr (stepAt n k j).len ∧ (stepAt n k j).idx ≤ (stepAt n k j).len ∧
      (j + 1 < (path n k).length → (stepAt n k (j + 1)).size = 640) := by
  obtain ⟨-, -, -, -, hc, -⟩ := path_facts hpre hs
  obtain ⟨h1, h2, h3⟩ := chain_get hc j hj
  rw [stepAt_eq hj]
  refine ⟨?_, h2, fun h' => by rw [stepAt_eq h']; exact h3 h'⟩
  by_cases h' : j + 1 < (path n k).length
  · simpa [h', stepAt_eq h'] using h1
  · simpa [h'] using h1

/-- The path's first `j` blocks are live, and the `j`th is not among them. -/
theorem freed_facts (hpre : DyingNextPre rt S σ0 fr m0) (hs : Sit fr n h k) {j : Nat}
    (hj : j < (path n k).length) :
    (∀ f ∈ freedTo n k j, f ∈ fr.blocks) ∧ (stepAt n k j).blk ∈ fr.blocks ∧
      (stepAt n k j).blk ∉ freedTo n k j ∧ freedTo n k (j + 1) = freedTo n k j ++ [(stepAt n k j).blk] := by
  obtain ⟨hin, -, hnd, -⟩ := path_facts hpre hs
  have hmem : (stepAt n k j) ∈ path n k := by rw [stepAt_eq hj]; exact List.getElem_mem hj
  refine ⟨fun f hf => ?_, hin _ hmem, fun hf => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact hin x (List.mem_of_mem_take hx)
  · -- the map's nodup splits at `j`
    have hsplit : (path n k).map Step.blk =
        freedTo n k j ++ (stepAt n k j).blk :: ((path n k).drop (j + 1)).map Step.blk := by
      rw [freedTo, stepAt_eq hj, ← List.map_cons, ← List.map_append, ← List.drop_eq_getElem_cons hj,
        List.take_append_drop]
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ hf _ List.mem_cons_self rfl
  · unfold freedTo
    rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem hj, stepAt_eq hj]
    rfl

/-! ## Memory not freed -/

/-- **A word of a block not freed** reads as at the entry. -/
theorem keep_get {F : List (BitVec 64 × Nat)} {d : MachineData}
    (hM : Mem rt σ0 m0 fr.blocks F d) {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) (hbF : b ∉ F)
    {o w : Nat} (how : o + w ≤ b.2) :
    ∀ i < w, d.dmem.get? (off b.1 o + BitVec.ofNat 64 i) =
      m0.dmem.get? (off b.1 o + BitVec.ofNat 64 i) := fun i hi => by
  rw [off, addr_add]; exact hM.2.2 b hb hbF _ (by omega)

/-- A `usize` of a block not freed. -/
theorem keep_usize {F : List (BitVec 64 × Nat)} {d : MachineData}
    (hM : Mem rt σ0 m0 fr.blocks F d) {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) (hbF : b ∉ F)
    {o v : Nat} (ho : o + 8 ≤ b.2) (h : UsizeAt m0.dmem (off b.1 o) v) :
    UsizeAt d.dmem (off b.1 o) v :=
  UsizeAt.of_eq h (keep_get hM hb hbF ho)

/-- A word of a block not freed. -/
theorem keep_word {F : List (BitVec 64 × Nat)} {d : MachineData}
    (hM : Mem rt σ0 m0 fr.blocks F d) {b : BitVec 64 × Nat} (hb : b ∈ fr.blocks) (hbF : b ∉ F)
    {o w v : Nat} (ho : o + w ≤ b.2) (h : WordAt m0.dmem (off b.1 o) w v) :
    WordAt d.dmem (off b.1 o) w v :=
  ProverAsm.Runtime.WordAt.of_agree h (keep_get hM hb hbF ho)

/-! ## After the step -/

/-- **The live blocks after the step** are live at the entry and not climbed. -/
theorem next_live (hpre : DyingNextPre rt S σ0 fr m0) (hs : Sit fr n h k) (hk : k < count n) :
    ∀ b ∈ restBlocks n (k + 1), b ∈ fr.blocks ∧ b ∉ climbed n k := by
  obtain ⟨hF, hbs, -⟩ := sit_pre hpre hs
  have hp := rest_perm n h k none hF hk
  have hpos : ∀ b ∈ restBlocks n k, 0 < b.2 := restBlocks_pos n k
  have hnd : (restBlocks n k).Nodup := nodup_of_apart (hbs ▸ blk_apart hpre) hpos
  have hnd' := hp.nodup_iff.mp hnd
  intro b hb
  refine ⟨hbs ▸ hp.symm.subset (List.mem_append_right _ hb), fun hc => ?_⟩
  exact (List.nodup_append.mp hnd').2.2 _ hc _ hb rfl

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
