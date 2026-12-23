module

public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# A sort's tail call into another sort of its slice

`ipnsort` tail-calls its `quicksort`, `quicksort` its `heapsort` or its small sort: with RSP and the return address
the caller's, the callee-saved registers the caller's, the slice at RDI and its length in RSI as they were, memory
changed only on the stack. The callee's state `d1` meets the caller's `SortPre` (`tail_pre`), and the callee's
`SortPost` from `d1` is the caller's from its entry (`tail_post`, by `RtPost.trans`): the caller's own run until the
jump wrote only its frame.
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Runtime.LibcWitness (LiveApart.kept GotSlots.frame)
open ProverAsm.Commit.X64.Finish (RtPost.trans)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {α : Type} {rt : Runtime} {S sz n0 : Nat} {σ : RtState}
  {At : DataMem → BitVec 64 → α → Prop} {xs : List α} {m0 d1 : MachineData}

/-- The bytes a sort's run may have changed before its tail call: its stack, the slice of `len` elements of `sz`
bytes, unmapped bytes. -/
def Before (S sz len : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 S p ∨ InRange (reg m0 .rdi) (sz * len) p ∨ (m0.dmem.get? p).isNone

/-- The GOT slots' bytes are kept. -/
theorem got_kept (hpre : SortPre rt S σ At sz n0 xs m0) (hso : SameOutside m0.dmem d1.dmem (Before S sz xs.length m0)) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, d1.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi => hso _ fun h => by
  have hw := (hpre.1.2.2.2.2.1.1 l hl).1
  rcases h with h | h | h
  · exact hpre.1.2.2.2.2.2 l hl i hi (ProverAsm.Runtime.LibcWitness.scratch_scratchRet h)
  · exact (hpre.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.2 l hl i hi h
  · have := hw.1 i hi
    revert h this
    cases m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) <;> simp

omit [Kraken.Labels] in
/-- **A tail call keeps RSP's alignment**: a `jmp`, not a `call`, enters the callee with the caller's RSP, so 8 past a
multiple of 16 as at the caller's entry. -/
theorem tail_align (hal : (rspOf m0).toNat % 16 = 8) (hrsp : rspOf d1 = rspOf m0) : (rspOf d1).toNat % 16 = 8 := by
  rw [hrsp]; exact hal

/-- **The callee's entry** meets the caller's precondition. -/
theorem tail_pre (hpre : SortPre rt S σ At sz n0 xs m0) (hrsp : rspOf d1 = rspOf m0) (hk : Kept m0.dmem d1.dmem)
    (hso : SameOutside m0.dmem d1.dmem (Before S sz xs.length m0)) (hinv : rt.Inv σ d1.dmem)
    (hv : ElemsAt At sz d1.dmem (reg m0 .rdi) xs) (hrdi : reg d1 .rdi = reg m0 .rdi)
    (hrsi : reg d1 .rsi = reg m0 .rsi) (hdf : d1.df = false) : SortPre rt S σ At sz n0 xs d1 := by
  obtain ⟨⟨⟨hs1, hs2, hs3⟩, -, hla, hsr, hg, hgo⟩, -, hn, hn0, hend, hisz, hrg, -, hal⟩ := hpre
  have hsr' : ∀ p, scratchRet d1 S p ↔ scratchRet m0 S p := fun p => by unfold scratchRet; rw [hrsp]
  have hsc' : ∀ p, scratch d1 S p ↔ scratch m0 S p := fun p => by unfold scratch; rw [hrsp]
  refine ⟨⟨⟨by rw [hrsp]; exact hs1, by rw [hrsp]; exact hs2, by rw [hrsp]; exact hs3.of_kept hk⟩, hinv,
    LiveApart.kept hla hk, fun p h => hsr p ((hsr' p).1 h), GotSlots.frame hg (fun l hl i hi => hso _ fun h => by
      rcases h with h | h | h
      · exact hgo l hl i hi (ProverAsm.Runtime.LibcWitness.scratch_scratchRet h)
      · exact (hrg.1 _ List.mem_cons_self).2.2 l hl i hi h
      · have := (hg.1 l hl).1.1 i hi
        revert h this
        cases m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) <;> simp),
    fun l hl i hi h => hgo l hl i hi ((hsr' _).1 h)⟩,
    by rw [hrdi]; exact hv, by rw [hrsi]; exact hn, hn0, by rw [hrdi]; exact hend, hisz, ?_, hdf, tail_align hal hrsp⟩
  obtain ⟨hall, hpw⟩ := hrg
  rw [hrdi]
  refine ⟨fun r hr => ?_, hpw⟩
  obtain ⟨⟨hnw, hap⟩, hown, hga⟩ := hall r hr
  exact ⟨⟨hnw, by unfold OffStack at *; rw [hrsp]; exact hap⟩, hown, hga⟩

/-- **The callee's return is the caller's**: `SortPost` from the callee's entry `d1`, with the caller's slice. -/
theorem tail_post {Sorted : List α → Prop} (hpre : SortPre rt S σ At sz n0 xs m0) (hrsp : rspOf d1 = rspOf m0)
    (hsv : Saved m0 d1) (hso : SameOutside m0.dmem d1.dmem (Before S sz xs.length m0)) (hinv : rt.Inv σ d1.dmem)
    (hrdi : reg d1 .rdi = reg m0 .rdi) {d2 : MachineData} (h : SortPost rt S σ At sz Sorted xs d1 d2) :
    SortPost rt S σ At sz Sorted xs m0 d2 := by
  unfold SortPost at h ⊢
  obtain ⟨σ', ys, hrt, hlive, hno, hv, hp, hs, hdf⟩ := h
  simp only [hrdi] at hrt hno hv
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1
  have hso' : SameOutside m0.dmem d1.dmem (fun p ↦ σ.own p ∨ scratch m0 S p ∨
      InRange (reg m0 .rdi) (sz * xs.length) p ∨ (m0.dmem.get? p).isNone) := fun p hp => hso p fun h => by
    rcases h with h | h | h
    · exact hp (.inr (.inl h))
    · exact hp (.inr (.inr (.inl h)))
    · exact hp (.inr (.inr (.inr h)))
  have h1 : RtPost rt S σ σ (InRange (reg m0 .rdi) (sz * xs.length)) m0 d1 :=
    ⟨hsv, hinv, LiveApart.kept hpre.1.2.2.1 hsv.2, hso', fun p h => .inl h,
      GotSlots.frame hpre.1.2.2.2.2.1 (got_kept hpre hso)⟩
  exact ⟨σ', ys, RtPost.trans h1 hrt hrsp le_rfl (fun _ h => h) hS0, hlive, hno, hv, hp, hs, hdf⟩

end

end

end ProverAsm.Bus.X64.Sort
