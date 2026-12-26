module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailCall
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import ProverX64V3Clmul.Field.Powers

/-!
# `Witness::prove`'s reduction table at a cut (x86-64)

`prove` reduces field products inline with the table `.LCPI220_0` (`redLabel`, `ProvePre.t220`),
which it loads RIP-relative. The entry's cut places no region at that label, and a cut cannot gain
a label region at an edge, so a cut that needs the table carries it as an ordinary read-only region
`r` (its base ghost set to the label's address at the edge that brings it in) with the alias
`redAlias r` (the walks resolve the label's address through it) and the words `redWords r`.
`At2.withRed` adds the words and the alias at a cut that already has the region: the table's bytes
are read bytes, which the function never writes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi get?_of_wordAt)

@[expose] public section

/-- The reduction table's two words in region `r`. -/
def redWords (r : Nat) : List Write := [⟨r, 0, 8, .lit gSpillLo⟩, ⟨r, 8, 8, .lit gSpillHi⟩]

/-- The reduction table's label at region `r`'s base. -/
def redAlias (r : Nat) : Sym × Nat × Int := (.label redLabel, r, 0)

/-- **A cut with the reduction table** in its region `r`: its words and its alias added. -/
def withRed (A : Cut2) (r : Nat) : Cut2 :=
  { A with words := A.words ++ redWords r, aliases := A.aliases ++ [redAlias r] }

end

/-! ## The table's bytes -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- `G_SPILL`'s two words. -/
theorem spillWord_lohi :
    ProverX64V3Clmul.Mle.EqEval.spillWord = gSpillLo + 2 ^ 64 * gSpillHi := by
  decide

/-- The table's bytes at the entry: read bytes, data memory. -/
theorem red_rd (he : Entry c) {i : Nat} (hi : i < 16) :
    c.Rd (addrOf redLabel + BitVec.ofNat 64 i) ∧
      (c.m0.dmem.get? (addrOf redLabel + BitVec.ofNat 64 i)).isSome :=
  ⟨he.t220.1.2.2 i hi, he.t220.1.1.1 i hi⟩

/-- A read byte is no outer memory. -/
theorem rd_notOutT (he : Entry c) {p : BitVec 64} (hp : c.Rd p) : ¬OutT c p := by
  obtain ⟨ho, hs, -, hps, hbl⟩ := he.rd p hp
  rintro ((h | h | h) | h)
  · exact ho h
  · exact hs (he.out_stack h).1
  · exact (he.rdX p hp).1 (.inl h)
  · exact (proofB_ps h).elim hps hbl

/-- The table's low word's bytes at the entry. -/
theorem red_lo (he : Entry c) {i : Nat} (hi : i < 8) :
    c.m0.dmem.get? (addrOf redLabel + BitVec.ofNat 64 (0 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 gSpillLo) i) := by
  rw [Nat.zero_add, get?_of_wordAt he.t220.1.1 (by omega), spillWord_lohi]
  interval_cases i <;> decide

/-- The table's high word's bytes at the entry. -/
theorem red_hi (he : Entry c) {i : Nat} (hi : i < 8) :
    c.m0.dmem.get? (addrOf redLabel + BitVec.ofNat 64 (8 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 gSpillHi) i) := by
  rw [get?_of_wordAt he.t220.1.1 (by omega), spillWord_lohi]
  interval_cases i <;> decide

end

/-! ## At a cut -/

public section

variable [Host] {k : Nat} {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The reduction table at a cut** whose region `r` is placed at the table: its words and alias
hold, when the cut's dirty ranges hold no read byte and its aliases hold. -/
theorem At2.withRed (he : Entry c) (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c))) {r : Nat}
    (hr : (A.envAt k g st.data).base r = addrOf redLabel)
    (hdirty : ∀ a, InLim (A.envAt k g st.data) A.dirty a → ¬c.Rd a)
    (hal : ∀ q ∈ A.aliases, q.1.eval (A.envAt k g st.data) =
      (A.envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    At2 k c.m0 2008 (OutT c) NoH (withRed A r) P g st (rtRel (RelC c)) := by
  -- A table byte now is the entry's: the function writes no read byte.
  have hkeep : ∀ i < 16, st.data.dmem.get? (addrOf redLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf redLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain ⟨hrd, hmap⟩ := red_rd he hi
    refine hA.frame _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hdirty _ h hrd
    · exact h
    · exact rd_notOutT he hrd h
    · exact not_unm_of_isSome hmap h
  refine hA.reshape (fun w hw i hi ↦ ?_) (fun q hq ↦ ?_) hA.p
  · rcases List.mem_append.mp hw with hw | hw
    · exact hA.m.known w hw i hi
    · simp only [redWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [hr]
      · rw [hkeep _ (by omega)]
        exact red_lo he hi
      · rw [hkeep _ (by omega)]
        exact red_hi he hi
  · rcases List.mem_append.mp hq with hq | hq
    · exact hal q hq
    · rw [List.mem_singleton] at hq
      subst hq
      simp only [redAlias, Sym.eval, hr, addrOf, BitVec.ofInt_ofNat, BitVec.add_zero]

end

end ProverX64V3Clmul.KeccakGkr.Prove
