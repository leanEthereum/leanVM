module

public import ProverAsm.Witness.Commit
public import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# `Flushes::pair`'s precondition holds

`pair_pre`: one entry state on which every hypothesis of `PairPre` holds at once, so it is not vacuous: a
`Flushes` whose `push` holds one element in a buffer of capacity `1` (full, so `grow_one` runs on it) and whose
`pull` holds none in a buffer of capacity `2`, both buffers live heap blocks; the moved `Vec`s 24 zero bytes each;
64 bytes of stack. The runtime is one whose invariant always holds, owning nothing, the two buffers its live
blocks; the labels are `ProverAsm.Witness.Commit`'s (every runtime GOT slot at `0`, holding `0`). The memory is
the bytes of a list of apart regions (`storeAll`), whose layout is checked once (`layOk`).
-/

@[expose] public section

namespace ProverAsm.Witness.Pair

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.Commit ProverAsm.Bus.X64.LayoutTables XmssAsm.Witness

set_option maxRecDepth 100000

/-- The `Flushes`. -/
abbrev fl : BitVec 64 := 0x10000

/-- RSP at the entry. -/
abbrev rsp : BitVec 64 := 0x70000

/-- The regions: the GOT slot, the stack and the return address, the `Flushes`' six words, the moved `Vec`s, the
two buffers. -/
def ents : List Ent := [
  (0, 8, z 8), (rsp - BitVec.ofNat 64 64, 72, z 72),
  (fl, 8, w 1), (off fl 8, 8, w 0x20000), (off fl 16, 8, w 1),
  (off fl 24, 8, w 2), (off (off fl 24) 8, 8, w 0x21000), (off (off fl 24) 16, 8, w 0),
  (0x11000, 24, z 24), (0x12000, 24, z 24), (0x20000, 24, z 24), (0x21000, 48, z 48)]

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dm : DataMem := storeAll {} ents

/-- Region `i` of the memory holds its bytes. -/
theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dm ents[i].1 ents[i].2.2 :=
  holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

/-- The runtime owns nothing; the two buffers are live. -/
def σ : RtState := ⟨fun _ ↦ False, [(0x20000, 24), (0x21000, 48)]⟩

/-- `push`'s buffer: capacity `1`. -/
def bP : Buf := ⟨1, 0x20000⟩

/-- `pull`'s buffer: capacity `2`. -/
def bL : Buf := ⟨2, 0x21000⟩

/-- The entry state. -/
def m : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rsp, rdi := UInt64.ofBitVec fl, rsi := 0x11000, rdx := 0x12000 }, dmem := dm }

theorem usize (i : Nat) (h : i < ents.length) {n : Nat} (hb : ents[i].2.2 = w n) (hn : n < 2 ^ 64) :
    UsizeAt dm ents[i].1 n :=
  ⟨hn, by have := hold i h; rw [hb] at this; exact this⟩

theorem stackOk : StackOk m 64 :=
  ⟨by decide, by decide, mapped_of (hold 1 (by decide)) 72 (by decide)⟩

theorem gotSlots : GotSlots σ dm :=
  gotSlots_at (g := 0) (v := 0) (by decide +kernel) (by decide +kernel)
    ⟨mapped_of (hold 0 (by decide)) 8 (by decide), (word0' 0 (by decide) 8 (by decide)).trans (by decide)⟩
    (by decide) (fun _ h ↦ h) (by decide)
where
  word0' (i : Nat) (hi : i < ents.length) (n : Nat) (hn : n ≤ ents[i].2.2.length) :
      wordOf dm ents[i].1 n = ((List.range n).map fun k ↦ (ents[i].2.2.getD k 0).toNat * 256 ^ k).sum :=
    wordOf_base (hold i hi) n hn

/-- **`Flushes::pair`'s precondition holds**, with 64 bytes of stack. -/
theorem pair_pre : PairPre rt 64 σ bP bL 1 0 m := by
  refine ⟨⟨stackOk, trivial, ⟨fun _ _ _ _ h ↦ h, ?_, fun b hb ↦ ?_⟩, fun _ _ h ↦ h, gotSlots,
      fun l hl i hi h ↦ ?_⟩,
    rfl, ⟨usize 2 (by decide) rfl (by decide), usize 3 (by decide) rfl (by decide),
      usize 4 (by decide) rfl (by decide), by decide, by decide, by decide, by decide⟩,
    ⟨usize 5 (by decide) rfl (by decide), usize 6 (by decide) rfl (by decide),
      usize 7 (by decide) rfl (by decide), by decide, by decide, by decide, by decide⟩,
    by decide, by decide, fun b hb ↦ ?_, mapped_of (hold 8 (by decide)) 24 (by decide),
    mapped_of (hold 9 (by decide)) 24 (by decide), ?_, fun _ _ h ↦ h, ?_⟩
  · show List.Pairwise (fun b b' ↦ b.1.toNat + b.2 ≤ b'.1.toNat ∨ b'.1.toNat + b'.2 ≤ b.1.toNat)
      [(0x20000#64, 24), (0x21000#64, 48)]
    decide
  · simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨mapped_of (hold 10 (by decide)) 24 (by decide), noWrap_of (by decide), by decide⟩
    · exact ⟨mapped_of (hold 11 (by decide)) 48 (by decide), noWrap_of (by decide), by decide⟩
  · rw [show gotAddr l = 0 from (by decide +kernel : ∀ l ∈ runtimeSyms, gotAddr l = 0) l hl] at h
    simp only [scratchRet, InRange] at h
    revert h
    have : i < 8 := hi
    show ¬((0#64 + BitVec.ofNat 64 i - (rsp - BitVec.ofNat 64 64)).toNat < 72)
    interval_cases i <;> decide
  · rw [show bP.block 24 ++ bL.block 24 = [(0x20000#64, 24), (0x21000#64, 48)] by decide] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨by simp [σ], mapped_of (hold 10 (by decide)) 24 (by decide), noWrap_of (by decide)⟩
    · exact ⟨by simp [σ], mapped_of (hold 11 (by decide)) 48 (by decide), noWrap_of (by decide)⟩
  · let L : List (BitVec 64 × Nat) :=
      [(fl, 48), (0x11000, 24), (0x12000, 24), (rsp - BitVec.ofNat 64 64, 72), (0x20000, 24), (0x21000, 48)]
    show ProverAsm.Statement.TranscriptTier.Disjoint L
    exact ⟨show ∀ r ∈ L, r.1.toNat + r.2 ≤ 2 ^ 64 by decide,
      show List.Pairwise (fun a b : BitVec 64 × Nat ↦ a.1.toNat + a.2 ≤ b.1.toNat ∨ b.1.toNat + b.2 ≤ a.1.toNat) L
        by decide⟩
  · exact gotApart_at (g := 0) (by decide +kernel) (by decide) (by decide) (by decide)

end ProverAsm.Witness.Pair

end
