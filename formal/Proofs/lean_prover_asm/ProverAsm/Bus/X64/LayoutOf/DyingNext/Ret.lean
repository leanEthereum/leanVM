module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Path

/-!
# `dying_next`: the return

`ret_done`: a `ret` leaf from a cut with the step's blocks freed, the iterator in the next state and
the result the step's handle, is `DyingNextPost`. Memory outside the runtime's, the scratch stack,
the front handle, the length, the result and the freed blocks is as at the entry: a byte of a block
not freed by `Keep`, any other by the walk's frame. `iter_next`: with an entry left, the iterator's
words and the live shape after the step (`front_next`) give `IterAt`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

/-- Where a run of `dying_next` ends: the return with `DyingNextPost`. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (fr : Front) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DyingNextPost rt S σ0 fr m0 st.data

/-- The step with an entry left. -/
theorem step_some {fr : Front} {n : Node} {h k : Nat} (hs : Sit fr n h k) (hk : k < count n) :
    fr.step = (.edge n h (k + 1), some (kvAt n h k), climbed n k) := by
  rcases hs with rfl | ⟨rfl, rfl⟩ <;> simp [Front.step, hk]

/-- The step with none left. -/
theorem step_none {fr : Front} {n : Node} {h k : Nat} (hs : Sit fr n h k) (hk : count n ≤ k) :
    fr.step = (.taken, none, pathBlocks n k) := by
  rcases hs with rfl | ⟨rfl, rfl⟩ <;> simp [Front.step, Nat.not_lt.mpr hk]

/-- **With none left, the `free`s lie in the step's blocks** (the whole path): the first `j` freed, and
the `j`th. -/
theorem end_free_T {fr : Front} {n : Node} {h kk : Nat} (hs : Sit fr n h kk) (hk : count n ≤ kk) {j : Nat}
    (hj : j < (path n kk).length) :
    (∀ f ∈ freedTo n kk j, f ∈ fr.step.2.2) ∧ (stepAt n kk j).blk ∈ fr.step.2.2 := by
  have hT : fr.step.2.2 = (path n kk).map Step.blk := by
    rw [step_none hs hk]; exact pathBlocks_eq n kk
  rw [hT]
  refine ⟨fun f hf => ?_, List.mem_map.mpr ⟨stepAt n kk j, ?_, rfl⟩⟩
  · unfold freedTo at hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact List.mem_map.mpr ⟨x, List.mem_of_mem_take hx, rfl⟩
  · rw [stepAt_eq hj]; exact List.getElem_mem hj

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- **In the climb, the `free`s lie in the step's blocks** (the climbed nodes): the first `j` freed,
and the `j`th, `j` below the entry's node. -/
theorem climb_free_T (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h kk : Nat} (hs : Sit fr n h kk)
    (hk : kk < count n) {pre : List Step} {s : Step} {post : List Step} {d : DataMem}
    (hsp : Split d n h kk pre s post) {j : Nat} (hj : j < pre.length) :
    (∀ f ∈ freedTo n kk j, f ∈ fr.step.2.2) ∧ (stepAt n kk j).blk ∈ fr.step.2.2 := by
  have hT : fr.step.2.2 = pre.map Step.blk := by
    rw [step_some hs hk]; exact hsp.2.2.2.2.1
  have hsub : ∀ {j' : Nat}, j' ≤ pre.length → ∀ f ∈ freedTo n kk j', f ∈ pre.map Step.blk :=
    fun {j'} hj' f hf => by
      unfold freedTo at hf
      rw [hsp.1, List.take_append_of_le_length hj'] at hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
      exact List.mem_map.mpr ⟨x, List.mem_of_mem_take hx, rfl⟩
  have hl := split_len hsp
  rw [hT]
  refine ⟨fun f hf => hsub (by omega) f hf, ?_⟩
  obtain ⟨-, -, -, hfx⟩ := freed_facts hpre hs (show j < (path n kk).length by omega)
  exact hsub (show j + 1 ≤ pre.length by omega) _
    (by rw [hfx]; exact List.mem_append_right _ (List.mem_singleton_self _))

/-- The iterator's and the result's ranges do not wrap. -/
theorem io_nw (hpre : DyingNextPre rt S σ0 fr m0) :
    (reg m0 .rsi).toNat + 72 ≤ 2 ^ 64 ∧ (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, ⟨hall, -⟩, -, -⟩ := pre_parts hpre
  exact ⟨(hall (reg m0 .rsi, 72) (by simp)).1.1, (hall (reg m0 .rdi, 24) (by simp)).1.1⟩

/-- **A byte a leaf may write** is on the scratch stack, the front handle, the length or the
result. -/
theorem stdW_mine (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S) {a : BitVec 64} (h : StdW m0 a) :
    scratch m0 S a ∨ InRange (reg m0 .rsi) 32 a ∨ InRange (off (reg m0 .rsi) 64) 8 a ∨
      InRange (reg m0 .rdi) 24 a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hI, hO⟩ := io_nw hpre
  have hsub := LayoutTables.rsp_sub (x := rspOf m0) hS0
  have h64 : (off (reg m0 .rsi) 64).toNat = (reg m0 .rsi).toNat + 64 := toNat_add_ofNat _ _ (by omega)
  rcases h with h | h | h | h
  · refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · exact .inr (.inr (.inr ((inRange_iff (by omega)).mpr h)))
  · exact .inr (.inl ((inRange_iff (by omega)).mpr h))
  · exact .inr (.inr (.inl ((inRange_iff (by omega)).mpr (by rw [h64]; omega))))

/-- **The return.** -/
theorem ret_done (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn c P g st (Rl σ0 fr)) (hc : Std c = true) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 64 c.toCut Sy a lim = true) (hl : StdLim (c.dirty ++ lim) = true)
    (hM : Mem rt σ0 m0 fr.blocks fr.step.2.2 st.data) (hF : ∀ f ∈ fr.step.2.2, f ∈ fr.blocks)
    (hit : IterAt st'.data.dmem (reg m0 .rsi) fr.step.1)
    (hh : HandleAt st'.data.dmem (reg m0 .rdi) fr.step.2.1) : Done rt S σ0 fr m0 st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sy lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hl2 : StdLim lim = true := by
    simp only [StdLim, List.all_append, Bool.and_eq_true] at hl ⊢; exact hl.2
  obtain ⟨hdf, ⟨σ, ⟨hinv, hla, hgot⟩, hown, hlive, hhole, hth⟩, hkeep⟩ :=
    mem_leaf hpre hS hA hc hm hw hl2 hF hM
  obtain ⟨hI, hO⟩ := io_nw hpre
  -- the bytes of the iterator and the result are none of the runtime's, data memory, in no block
  have hio : ∀ p, InRange (reg m0 .rsi) 72 p ∨ InRange (reg m0 .rdi) 24 p →
      (m0.dmem.get? p).isSome ∧ ¬σ0.own p ∧ ¬InBlocks fr.blocks p := fun p hp => by
    have hw : Wide m0 p := by
      rcases hp with hp | hp
      · exact .inr (.inr ((inRange_iff hI).mp hp))
      · exact .inr (.inl ((inRange_iff hO).mp hp))
    obtain ⟨h1, h2, h3, -⟩ := stdW_facts hpre hS hw
    exact ⟨h1, h2, h3⟩
  refine ⟨e1, e2, σ, ⟨rtPostFree_saved (σ := σ0)
      (G := fun p => ∃ b ∈ fr.step.2.2, InRange b.1 b.2 p) e3
      (fun p hp => by
        rcases hp with h | ⟨b, hbT, -, hin⟩
        · exact .inl h
        · exact .inr ⟨b, hbT, hin⟩),
      hinv, hla, fun p hp => ?_, fun p ho => ?_, hgot, hth⟩,
    fun p hp ho => ?_, hlive, hit, hh, hdf, hhole⟩
  · -- the frame
    by_cases hb : InBlocks fr.blocks p
    · obtain ⟨b, hb, hin⟩ := hb
      by_cases hbF : b ∈ fr.step.2.2
      · exact absurd (.inr (.inr (.inl (.inr (.inr (.inr ⟨b, hbF, hin⟩)))))) hp
      · obtain ⟨-, -, -, -, hnw, -⟩ := blk_facts hpre hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
        exact hkeep b hb hbF i hi
    · refine e4 p fun h => hp ?_
      rcases h with h | h | h | h
      · have hW := std_lim hpre hS hA hc hl h
        rcases stdW_mine hpre hS hW with h | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl (.inl h)))
        · exact .inr (.inr (.inl (.inr (.inl h))))
        · exact .inr (.inr (.inl (.inr (.inr (.inl h)))))
      · exact h.elim
      · rcases h with h | h | h
        · exact .inl h
        · refine .inr (.inl ?_)
          obtain ⟨hS0, -⟩ := stack_bounds hpre
          have hsub := LayoutTables.rsp_sub (x := rspOf m0) hS0
          unfold scratch
          rw [inRange_iff (by rw [hsub]; omega), hsub] at h ⊢
          omega
        · exact absurd h hb
      · exact .inr (.inr (.inr h))
  · rcases hown p ho with h | h | ⟨b, hb, hin⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inr ⟨b, hb, hin⟩))))
  · obtain ⟨h1, h2, h3⟩ := hio p hp
    rcases hown p ho with h | h | ⟨b, hb, hin⟩
    · exact h2 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h1; cases h1
    · exact h3 ⟨b, hF b hb, hin⟩

/-- **The live shape after the step**, in memory with the climbed nodes freed. -/
theorem front_next (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h k : Nat} (hs : Sit fr n h k)
    (hk : k < count n) {d : MachineData} (hM : Mem rt σ0 m0 fr.blocks (climbed n k) d) :
    FrontAt d.dmem h none n (k + 1) := by
  obtain ⟨hF, -⟩ := sit_pre hpre hs
  refine frontAt_congr n (frontAt_succ n h k none hF hk) fun b hb i hi => ?_
  obtain ⟨h1, h2⟩ := next_live hpre hs hk b hb
  exact hM.2.2 b h1 h2 i hi

/-- **The iterator after a step with an entry left.** -/
theorem iter_next (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h k : Nat} (hs : Sit fr n h k)
    (hk : k < count n) {d : MachineData} (hM : Mem rt σ0 m0 fr.blocks (climbed n k) d)
    (h0 : UsizeAt d.dmem (reg m0 .rsi) 1)
    (h8 : UsizeAt d.dmem (off (reg m0 .rsi) 8) (frontEdge n (k + 1)).1.toNat)
    (h16 : UsizeAt d.dmem (off (reg m0 .rsi) 16) 0)
    (h24 : UsizeAt d.dmem (off (reg m0 .rsi) 24) (frontEdge n (k + 1)).2)
    (h64 : UsizeAt d.dmem (off (reg m0 .rsi) 64) (count n - (k + 1))) :
    IterAt d.dmem (reg m0 .rsi) fr.step.1 := by
  rw [step_some hs hk]
  exact ⟨hk, h0, h8, h16, h24, h64, front_next hpre hs hk hM⟩

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
