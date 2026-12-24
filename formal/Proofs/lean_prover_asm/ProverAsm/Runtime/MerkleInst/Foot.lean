module

public import ProverAsm.Runtime.MerkleInst.Kept
public import ProverAsm.Runtime.MerkleInst.Claim

/-!
# A claim's footprint, on any memory

The pool's contract takes the claims' footprints on every memory (`ConfinedB`), not only on the memories
the representation reaches. On any memory, a claim's effect (its steps from the claims' first state) writes
only:

- the builder's nodes and counters (`InBuilder`: `memStep` writes a node the tree holds and a counter the
  builder holds);
- the header's words of the `OnceLock` (`HdrW`: the flags' pointer, count and `Once` word);
- the `G0` bytes at `a` where it places the flags when their `Once` is not complete (`fa` constant, `a`);
- the flags' block of its result (`FlagsBlk`): the claim sets its flag only when the flags are `G0` bytes of
  `Arena` (`Skip`), off the header, so the block it writes in is the result's.

`eff_foot` states it; `FlagsBlk` grows along the steps (`steps_flagsBlk`): a block once allocated keeps its
address and count.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-- The header's words a claim writes: the flags' pointer (`PtrWord`), their count and the `Once` word
(`F`). -/
def HdrW (p q : BitVec 64) : Prop := PtrWord p q ∨ F p q

/-- **The flags' block** of memory `d`, once allocated. -/
def FlagsBlk (p : BitVec 64) (d : DataMem) (q : BitVec 64) : Prop :=
  OnceDone p d ∧ InRange (flagsPtr p d) (flagsLen p d) q

section Foot

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {Arena Free : BitVec 64 → Prop} {a : BitVec 64}

/-- Memory that agrees on the header has the same flags' block. -/
theorem flagsBlk_congr {d d' : DataMem}
    (h : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    FlagsBlk p d' = FlagsBlk p d := by
  have hw : ∀ o n, o + n ≤ mbBytes → wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
    fun o n ho ↦ wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact h _ (by omega)
  have e1 : OnceDone p d' = OnceDone p d := by unfold OnceDone; rw [hw mbOnce 4 (by decide)]
  have e2 : flagsPtr p d' = flagsPtr p d := by unfold flagsPtr; rw [hw mbFlagsPtr 8 (by decide)]
  have e3 : flagsLen p d' = flagsLen p d := by unfold flagsLen; rw [hw mbFlagsLen 8 (by decide)]
  funext q; unfold FlagsBlk; rw [e1, e2, e3]

/-- **An absorb's step writes only the builder's nodes and counters.** -/
theorem memStep_get (pc : AbsorbPc) (d : DataMem) {q : BitVec 64} (hq : ¬ InBuilder base uptr N cut q) :
    (memStep cx base uptr N cut pc d).1.get? q = d.get? q := by
  match pc with
  | .start _ _ => rfl
  | .claimed _ _ => exact putNodes_get_outB _ hq d
  | .node 0 _ _ _ => rfl
  | .node (_ + 1) _ _ _ => exact putNodes_get_outB _ hq d
  | .arrive _ level first _ =>
    simp only [memStep]
    split
    · rename_i hin
      rw [putUnit, get?_writeBytes _ _ _ _ 8 (by decide)]
      exact ite_eq_right fun h ↦ hq (.inr ⟨_, _, hin, h⟩)
    · rfl
  | .done => rfl

/-- An absorb's step keeps the header, which is no node or counter. -/
theorem memStep_hdr (hL : Layout p base uptr N cut Arena Free) (pc : AbsorbPc) (d : DataMem) :
    ∀ i < mbBytes, (memStep cx base uptr N cut pc d).1.get? (p + BitVec.ofNat 64 i) =
      d.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ memStep_get pc d (hL.hdr i hi).1

/-- A byte of `Arena` is in no header word. -/
theorem arena_hdr (hL : Layout p base uptr N cut Arena Free) {q : BitVec 64} (hq : Arena q) {i : Nat}
    (hi : i < mbBytes) : q ≠ p + BitVec.ofNat 64 i := fun e ↦ (hL.hdr i hi).2.1 (e ▸ hq)

/-- **A claim's flag `xchg` and allocation, off the header words, the flags' `G0` bytes at `a` and the
result's flags' block**, when the claim does not skip: they keep the byte. The flags are then `G0` bytes of
`Arena` (allocated before, or at `a`), off the header, so the result's block is the one the flag is in. -/
theorem claimMem_foot (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {d : DataMem} {t : Nat}
    (hs : ¬ Skip cx p Arena d t) :
    (∀ q, ¬ HdrW p q → ¬ FlagsBlk p (claimMem cx p (fun _ ↦ a) d t) q →
        (claimMem cx p (fun _ ↦ a) d t).get? q = d.get? q) ∧
      FlagsBlk p (claimMem cx p (fun _ ↦ a) d t) = FlagsBlk p (preClaim cx p (fun _ ↦ a) d) ∧
      (OnceDone p d → FlagsBlk p (claimMem cx p (fun _ ↦ a) d t) = FlagsBlk p d) := by
  have ht : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hs (.inl h)
  -- the memory before the `xchg`: its flags `G0` bytes of `Arena`
  have hpre : OnceDone p (preClaim cx p (fun _ ↦ a) d) ∧
      flagsLen p (preClaim cx p (fun _ ↦ a) d) = cx.G0 ∧
      ∀ i < cx.G0, Arena (flagsPtr p (preClaim cx p (fun _ ↦ a) d) + BitVec.ofNat 64 i) := by
    unfold preClaim
    split
    · rename_i ho
      have h2 : FlagsIn p Arena d ∧ flagsLen p d = cx.G0 :=
        Classical.byContradiction fun h ↦ hs (.inr ⟨ho, .inr h⟩)
      exact ⟨ho, h2.2, fun i hi ↦ h2.1.2 i (by rw [h2.2]; exact hi)⟩
    · exact ⟨initFlags_once d, initFlags_len d, fun i hi ↦ by rw [initFlags_ptr]; exact hfa i hi⟩
  obtain ⟨ho', hlen', har'⟩ := hpre
  -- the `xchg` keeps the header
  have hhdr : ∀ i < mbBytes, (claimMem cx p (fun _ ↦ a) d t).get? (p + BitVec.ofNat 64 i) =
      (preClaim cx p (fun _ ↦ a) d).get? (p + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [claimMem_eq]; exact setFlag_hdr hL (har' t ht) hi
  have hblk : FlagsBlk p (claimMem cx p (fun _ ↦ a) d t) = FlagsBlk p (preClaim cx p (fun _ ↦ a) d) :=
    flagsBlk_congr hhdr
  refine ⟨fun q hH hB ↦ ?_, hblk, fun ho ↦ ?_⟩
  · have hne : ¬ (q - (flagsPtr p (preClaim cx p (fun _ ↦ a) d) + BitVec.ofNat 64 t)).toNat < 1 := fun h ↦ by
      apply hB
      rw [hblk, eq_of_sub_lt_one h]
      exact ⟨ho', by rw [hlen']; exact inRange_add ht⟩
    rw [claimMem_eq, setFlag_get, ite_eq_right hne]
    unfold preClaim
    split
    · rfl
    · rename_i ho
      have h4 : ¬ (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 := fun h ↦ hH (.inr (inRange_once_F h))
      have h8 : ¬ (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 := fun h ↦
        hH (.inr (inRange_mono h (by decide)))
      have hP : ¬ (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := fun h ↦ hH (.inl h)
      have hG : ¬ (q - a).toNat < cx.G0 := fun h ↦ hB (by
        rw [hblk]; unfold preClaim; rw [ite_eq_right ho]
        exact ⟨initFlags_once d, by rw [initFlags_ptr, initFlags_len]; exact h⟩)
      rw [initFlags_get, ite_eq_right h4, ite_eq_right h8, ite_eq_right hP, ite_eq_right hG]
  · rw [hblk]; unfold preClaim; rw [ite_eq_left ho]

/-- **A claim's step, off the header words, the flags' bytes at `a`, the nodes and counters and its
result's flags' block, keeps the byte; a flags' block allocated before it stays.** -/
theorem cstep_foot (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (t : Nat) (s : DataMem × MLoc) :
    (∀ q, ¬ HdrW p q → ¬ InBuilder base uptr N cut q →
      ¬ FlagsBlk p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 q →
        (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1.get? q = s.1.get? q) ∧
      ∀ q, FlagsBlk p s.1 q → FlagsBlk p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 q := by
  unfold cstep
  split
  · rw [flagsBlk_congr (memStep_hdr hL _ _)]
    exact ⟨fun q _ hb _ ↦ memStep_get _ _ hb, fun _ h ↦ h⟩
  · split
    · exact ⟨fun _ _ _ _ ↦ rfl, fun _ h ↦ h⟩
    · rename_i hs
      obtain ⟨hf, -, hkeep⟩ := claimMem_foot (t := t) (d := s.1) hL hfa hs
      rw [flagsBlk_congr (memStep_hdr hL _ _)]
      refine ⟨fun q hH hb hB ↦ (memStep_get _ _ hb).trans (hf q hH hB), fun q h ↦ ?_⟩
      rw [hkeep h.1]; exact h

/-- **A claim's steps, off the header words, the flags' bytes at `a`, the nodes and counters and their
result's flags' block, keep the byte; a flags' block allocated before them stays.** -/
theorem steps_foot (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) :
    ∀ (ts : List Nat) (s : DataMem × MLoc),
      (∀ q, ¬ HdrW p q → ¬ InBuilder base uptr N cut q →
        ¬ FlagsBlk p (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) s).1 q →
          (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) s).1.get? q = s.1.get? q) ∧
        ∀ q, FlagsBlk p s.1 q →
          FlagsBlk p (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) s).1 q
  | [], s => ⟨fun _ _ _ _ ↦ rfl, fun _ h ↦ h⟩
  | t :: ts, s => by
    obtain ⟨h1, h2⟩ := cstep_foot (cx := cx) hL hfa c t s
    obtain ⟨g1, g2⟩ := steps_foot hL hfa c ts (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s)
    exact ⟨fun q hH hb hB ↦ (g1 q hH hb hB).trans (h1 q hH hb fun h ↦ hB (g2 q h)),
      fun q h ↦ g2 q (h2 q h)⟩

/-- **A claim's effect writes only the header words, the nodes and counters and its result's flags'
block**, on any memory, the flags placed at `a` in `Arena` (`ConfinedB`'s footprint, its allocated block
`FlagsBlk`): the `G0` bytes at `a` it writes are its result's flags' block. -/
theorem eff_footB (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (first : Nat) (c : Claim) (d : DataMem) :
    SameOutside d (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1
      (fun q ↦ HdrW p q ∨ InBuilder base uptr N cut q ∨
        FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1 q) :=
  fun q hq ↦ (steps_foot (cx := cx) hL hfa c (claimLabels first c) (d, l0 c)).1 q (fun h ↦ hq (.inl h))
    (fun h ↦ hq (.inr (.inl h))) fun h ↦ hq (.inr (.inr h))

/-- **A claim's effect writes only the header words, the flags' bytes at `a`, the nodes and counters and its
result's flags' block** (`eff_footB`, with the bytes at `a` named). -/
theorem eff_foot (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (first : Nat) (c : Claim) (d : DataMem) :
    SameOutside d (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1
      (fun q ↦ HdrW p q ∨ (∃ i < cx.G0, q = a + BitVec.ofNat 64 i) ∨ InBuilder base uptr N cut q ∨
        FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1 q) :=
  fun q hq ↦ eff_footB hL hfa first c d q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inr h))

/-- **A claim's effect keeps a flags' block allocated before it.** -/
theorem eff_flagsBlk (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (first : Nat) (c : Claim) (d : DataMem) {q : BitVec 64}
    (h : FlagsBlk p d q) :
    FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1 q :=
  (steps_foot (cx := cx) hL hfa c (claimLabels first c) (d, l0 c)).2 q h

/-- **A claim's step allocates its flags only at `a`**: the result's flags' block is the one before or
the `G0` bytes at `a`. -/
theorem cstep_flagsBlk (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (t : Nat) (s : DataMem × MLoc)
    {q : BitVec 64} (h : FlagsBlk p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 q) :
    FlagsBlk p s.1 q ∨ ∃ i < cx.G0, q = a + BitVec.ofNat 64 i := by
  unfold cstep at h
  split at h
  · rw [flagsBlk_congr (memStep_hdr hL _ _)] at h; exact .inl h
  · split at h
    · exact .inl h
    · rename_i hs
      obtain ⟨-, hpre, -⟩ := claimMem_foot (t := t) (d := s.1) hL hfa hs
      rw [flagsBlk_congr (memStep_hdr hL _ _), hpre] at h
      unfold preClaim at h
      split at h
      · exact .inl h
      · obtain ⟨-, hr⟩ := h
        rw [initFlags_ptr, initFlags_len] at hr
        exact .inr ⟨_, hr, eq_add_of_inRange hr⟩

/-- A claim's steps allocate their flags only at `a`. -/
theorem steps_flagsBlk (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) :
    ∀ (ts : List Nat) (s : DataMem × MLoc) {q : BitVec 64},
      FlagsBlk p (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) s).1 q →
        FlagsBlk p s.1 q ∨ ∃ i < cx.G0, q = a + BitVec.ofNat 64 i
  | [], _, _, h => .inl h
  | t :: ts, s, q, h => by
    rcases steps_flagsBlk hL hfa c ts _ h with h1 | h1
    · exact cstep_flagsBlk hL hfa c t s h1
    · exact .inr h1

/-- **A claim's effect's flags' block is the one before it or the `G0` bytes at `a`.** -/
theorem eff_flagsBlk_cases (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (first : Nat) (c : Claim) (d : DataMem)
    {q : BitVec 64}
    (h : FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1 q) :
    FlagsBlk p d q ∨ ∃ i < cx.G0, q = a + BitVec.ofNat 64 i :=
  steps_flagsBlk (cx := cx) hL hfa c (claimLabels first c) (d, l0 c) h

end Foot

end MerkleInst

end

#guard_axioms MerkleInst.eff_foot
#guard_axioms MerkleInst.eff_footB
#guard_axioms MerkleInst.eff_flagsBlk
#guard_axioms MerkleInst.eff_flagsBlk_cases

end ProverAsm.Runtime
