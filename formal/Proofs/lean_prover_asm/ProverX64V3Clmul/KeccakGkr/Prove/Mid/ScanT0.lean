module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanSteps0B

/-!
# `Witness::prove`'s scan of table `0` (`committed_weights`): the loops (x86-64)

`T0`: from table `0`'s first slot (`c289`) the scan reaches `Exit0`: a stop, table `1`'s first
slot (`c457`), table `0`'s groups (`c616`) or the groups built (`c702`). Each loop ends by an
induction: the inner loops on the steps left in the slot (`32 - tOf`), the slots' loops on the
slots left (`nSlots - sOf`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Kraken.Labels] {c : Call}

/-- The inner loop's step is below `32`. -/
theorem InnerAt.tOf_lt {t : Nat} {g : Nat → BitVec 64} (h : InnerAt c t g) : tOf g < 32 := by
  obtain ⟨t', ht', h66, -⟩ := h
  simp only [tOf, h66, toNat_ofNat_lt (show 48 * t' < 2 ^ 64 by omega)]
  omega

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **Phase `b`'s inner loop of table `0`** (`c361`): `Exit0`, or the next slot (`c347`). -/
theorem I361 (hp : Placed WitnessProve.code k) (he : Entry c) (hre : ReallocSpec c.rt c.S)
    (m : Nat) : ∀ {g : Nat → BitVec 64} {st : MachineState}, 32 - tOf g ≤ m →
      At2 k c.m0 2008 (Out c) NoH c361 (P361 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (PushExit0 c k g) st := by
  induction m with
  | zero =>
    intro g st hm hA
    have := hA.p.inner.tOf_lt
    omega
  | succ m ih =>
    intro g st hm hA
    have htl := hA.p.inner.tOf_lt
    refine (c361_step hp he hre hA).bind fun st1 h ↦ ?_
    rcases h with h | h | ⟨g1, hB, hs, ht⟩ | ⟨g1, hB, hs⟩ | ⟨g1, hB, hs⟩
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)
    · exact (ih (by omega) hB).mono fun _ h ↦
        h.imp_right fun ⟨g2, h2, hs2⟩ ↦ ⟨g2, h2, by rw [hs2, hs]⟩
    · exact (c337_step hp he hB).mono fun _ h ↦
        h.imp_right fun ⟨g2, h2, hs2⟩ ↦ ⟨g2, h2, by rw [hs2, hs]⟩
    · refine (c398_step hp he hB).bind fun st2 h ↦ ?_
      rcases h with h | ⟨g2, hC, hs2⟩
      · exact .done _ (.inl (.inl h))
      · exact (c414_step hp he hC).mono fun _ h ↦
          h.imp_right fun ⟨g3, h3, hs3⟩ ↦ ⟨g3, h3, by rw [hs3, hs2, hs]⟩

/-- **Phase `b`'s slots of table `0`** (`c347`), the slots left at most `n`: `Exit0`. -/
theorem L347 (hp : Placed WitnessProve.code k) (he : Entry c) (hre : ReallocSpec c.rt c.S)
    (n : Nat) : ∀ {g : Nat → BitVec 64} {st : MachineState}, nSlots c 0 - sOf g ≤ n →
      At2 k c.m0 2008 (Out c) NoH c347 (P347 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (Exit0 c k) st := by
  induction n with
  | zero =>
    intro g st hn hA
    have := hA.p.lt
    omega
  | succ n ih =>
    intro g st hn hA
    have hlt := hA.p.lt
    refine (c347_step hp he hA).bind fun st1 h ↦ ?_
    rcases h with h | ⟨g1, hB, hs, -⟩
    · exact .done _ (.inl h)
    refine (I361 hp he hre 32 (by omega) hB).bind fun st2 h ↦ ?_
    rcases h with h | ⟨g2, hC, hs2⟩
    · exact .done _ h
    · exact ih (by omega) hC

/-- **Phase `a`'s inner loop of table `0`** (`c298`): `Exit0`, or the next slot (`c289`). -/
theorem I298 (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hre : ReallocSpec c.rt c.S) (m : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, 32 - tOf g ≤ m →
      At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (fun st' ↦ Exit0 c k st' ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g' st' (rtRel (RelC c)) ∧ sOf g' = sOf g + 1) st := by
  induction m with
  | zero =>
    intro g st hm hA
    have := hA.p.inner.tOf_lt
    omega
  | succ m ih =>
    intro g st hm hA
    have htl := hA.p.inner.tOf_lt
    refine (c298_step hp he hmal hA).bind fun st1 h ↦ ?_
    rcases h with h | ⟨g1, hB⟩ | h | ⟨g1, hB, hs, ht⟩
    · exact .done _ (.inl h)
    · refine (c317_step hp he hB).bind fun st2 h ↦ ?_
      rcases h with h | ⟨g2, hC, -⟩
      · exact .done _ (.inl (.inl h))
      refine (c319_step hp he hC).bind fun st3 h ↦ ?_
      rcases h with h | ⟨g3, hD, -⟩
      · exact .done _ (.inl h)
      · exact (L347 hp he hre _ le_rfl hD).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
    · exact (ih (by omega) hB).mono fun _ h ↦
        h.imp_right fun ⟨g2, h2, hs2⟩ ↦ ⟨g2, h2, by rw [hs2, hs]⟩

/-- **Phase `a`'s slots of table `0`** (`c289`), the slots left at most `n`: `Exit0`. -/
theorem L289 (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hre : ReallocSpec c.rt c.S) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, nSlots c 0 - sOf g ≤ n →
      At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g st (rtRel (RelC c)) →
      Eventually (step1 Host.exe) (Exit0 c k) st := by
  induction n with
  | zero =>
    intro g st hn hA
    have := hA.p.lt
    omega
  | succ n ih =>
    intro g st hn hA
    have hlt := hA.p.lt
    refine (c289_step hp he hA).bind fun st1 h ↦ ?_
    rcases h with h | ⟨g1, hB, h64, -⟩
    · exact .done _ (.inl h)
    have hs : sOf g1 = sOf g := by simp only [sOf, h64]
    refine (I298 hp he hmal hre 32 (by omega) hB).bind fun st2 h ↦ ?_
    rcases h with h | ⟨g2, hC, hs2⟩
    · exact .done _ h
    · exact ih (by omega) hC

/-- **Table `0`'s scan** from its first slot (`c289`): a stop, table `1`'s first slot (`c457`),
table `0`'s groups (`c616`) or the groups built (`c702`). -/
theorem T0 (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hre : ReallocSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (Exit0 c k) st :=
  L289 hp he hmal hre _ le_rfl hA

end

end ProverX64V3Clmul.KeccakGkr.Prove
