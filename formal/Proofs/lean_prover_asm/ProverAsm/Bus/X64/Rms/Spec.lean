module

public import ProverAsm.Bus.X64.Rms.BlockNext
public import ProverAsm.Bus.X64.Rms.Final
public import ProverAsm.Heavy

/-!
# `round_message_scalar`'s window meets its contract

The loops, each by a measure (`NativeRustcX64.Sym.loop`):

- `search_loop`: the search for the first run not skipped, by its size (ghost 54);
- `pairs_loop`: a block's pairs, by the pairs left in the block;
- `runs_loop`: the runs' head and the peeked run, by the runs left (a run's head before its peek);
- `blocks_loop`: the blocks' head, by the rows left in the window; a block's end (`block_step`)
  moves past the block, or through the runs' loop to a later block, or to the final store.

`rms_spec`: entry → `s11` → `c18` → the search → `n63` → the loops → the final store and the return
(`f923_step`), or a panic.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

/-- The search at its size `n`. -/
def SrchI (identity : List (Nat × Nat)) (R fullPairs index : Nat) (m0 : MachineData) (n : Nat) (st : MachineState) :
    Prop :=
  ∃ g, AtR k S m0 l39 (Q39 identity R fullPairs index m0) g st ∧ n = (g 54).toNat

/-- **The search**: its steps, to its last. -/
theorem search_loop (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S) :
    ∀ {n : Nat} {st : MachineState}, SrchI (k := k) (S := S) identity R fullPairs index m0 n st →
      Eventually (step1 Host.exe) (fun st => ∃ g, AtR k S m0 e47 (Q47 identity R fullPairs index m0) g st) st := by
  refine loop _ ?_
  rintro _ _ ⟨_, hA, hn⟩
  refine (l39_step hp hI hS hA).mono fun _ h => ?_
  obtain ⟨g', ⟨hA', hlt⟩ | hA'⟩ := h
  · exact .inr ⟨_, by omega, g', hA', rfl⟩
  · exact .inl ⟨g', hA'⟩

/-- The pair loop of the block from `p0`, the run's end `G`, at `n` pairs left. -/
def PairsI (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 : Nat) (G : BitVec 64) (n : Nat) (st : MachineState) : Prop :=
  ∃ g p, AtR k S m0 h0 (QH R fullPairs index identity eq values m0 p0 p) g st ∧ g 42 = G ∧
    n = eq.blockEnd G.toNat p0 - p

/-- **A block's pairs**: from the pair loop's head, the block's end (or a panic). -/
theorem pairs_loop (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 736 ≤ S)
    {p0 : Nat} {G : BitVec 64} :
    ∀ {n : Nat} {st : MachineState}, PairsI (k := k) (S := S) R fullPairs index identity eq values m0 p0 G n st →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        ∃ g, AtR k S m0 e715 (QE R fullPairs index identity eq values m0 p0) g st ∧ g 42 = G) st := by
  refine loop _ ?_
  rintro _ _ ⟨g, p, hA, h42, hn⟩
  have hlt : p < eq.blockEnd G.toNat p0 := by
    have := hA.p.2.1.lt
    rwa [hA.p.2.1.w.bend, h42] at this
  refine (h0_step hp hI hS hA).bind fun _ h1 => ?_
  rcases h1 with hs | ⟨g1, hA1, e1⟩
  · exact .done _ (.inl (.inl hs))
  refine (body_step hp hI (by omega) hA1).bind fun _ ⟨g2, hA2, e2⟩ => ?_
  refine (c474_step hp hI (by omega) hA2).mono fun _ ⟨g3, h3⟩ => ?_
  rcases h3 with ⟨hA3, e3⟩ | ⟨hA3, e3, -⟩
  · exact .inr ⟨_, by omega, g3, p + 1, hA3, by rw [e3, e2, e1, h42], rfl⟩
  · exact .inl (.inr ⟨g3, hA3, by rw [e3, e2, e1, h42]⟩)

/-- **A block**: from the blocks' head, past the block (or a panic). -/
theorem block_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 736 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtR k S m0 k142 (QK R fullPairs index identity eq values m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      BNext (k := k) (S := S) R fullPairs index identity eq values m0 (g 60).toNat g st') st := by
  have hS' : 728 ≤ S := by omega
  refine (k142_step hp hI hS' hA).bind fun _ ⟨g1, hA1, e1⟩ => ?_
  refine (pairs_loop hp hI hS ⟨g1, _, hA1, rfl, rfl⟩).bind fun _ h2 => ?_
  rcases h2 with hs | ⟨g2, hA2, e2⟩
  · exact .done _ (.inl hs)
  refine (e715_step hp hI hS hA2).bind fun _ h3 => ?_
  rcases h3 with hs | ⟨g3, j', T, Sr, hA3, e3⟩
  · exact .done _ (.inl hs)
  refine (x802_step hp hI hS' hA3).bind fun _ ⟨g4, hA4, e4⟩ => ?_
  refine (c834_step hp hI hS' hA4).bind fun _ ⟨g5, hA5, e5⟩ => ?_
  refine (c875_step hp hI hS' hA5).mono fun _ ⟨g6, h6⟩ => .inr ⟨g6, ?_⟩
  rcases h6 with ⟨hA6, hlt, e6⟩ | h | h
  · exact .inl ⟨hA6, hlt, by rw [e6, e5, e4, e3, e2, e1]⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Where the runs' loop from the position `pos0` goes: a block's head at or past it, or the final
store. -/
def RunsOut (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (pos0 : Nat) (st : MachineState) : Prop :=
  ∃ g, (AtR k S m0 k142 (QK R fullPairs index identity eq values m0) g st ∧ pos0 ≤ (g 60).toNat) ∨
    AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st

/-- The runs' loop past `pos0` at run `j`: its head, or the peeked run after it (`n`). -/
def RunsI (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (pos0 n : Nat) (st : MachineState) : Prop :=
  ∃ g j,
    (AtR k S m0 r103 (QR R fullPairs index identity eq values m0 j) g st ∧ pos0 ≤ (g 102).toNat ∧
      n = 2 * (identity.length - j) + 2) ∨
    (AtR k S m0 q116 (Q116 R fullPairs index identity eq values m0 j) g st ∧ pos0 ≤ (g 102).toNat ∧
      n = 2 * (identity.length - j) + 1)

/-- **The runs' loop**: the runs' head and the peeked run, to a block's head or the final store. -/
theorem runs_loop (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {pos0 : Nat} :
    ∀ {n : Nat} {st : MachineState}, RunsI (k := k) (S := S) R fullPairs index identity eq values m0 pos0 n st →
      Eventually (step1 Host.exe) (RunsOut (k := k) (S := S) R fullPairs index identity eq values m0 pos0) st := by
  refine loop _ ?_
  rintro _ _ ⟨_, j, h⟩
  rcases h with ⟨hA, hp0, hn⟩ | ⟨hA, hp0, hn⟩
  · refine (r103_step hp hI hS hA).mono fun _ ⟨g', h'⟩ => ?_
    rcases h' with ⟨hA', e'⟩ | ⟨hA', e'⟩
    · exact .inl ⟨g', .inl ⟨hA', by omega⟩⟩
    · exact .inr ⟨_, by omega, g', j, .inr ⟨hA', by omega, rfl⟩⟩
  · obtain ⟨-, -, -, hj, -⟩ := hA.p.2
    refine (q116_step hp hI hS hA).mono fun _ ⟨g', h'⟩ => ?_
    rcases h' with hF | ⟨hA', hle⟩ | ⟨hA', e'⟩
    · exact .inl ⟨g', .inr hF⟩
    · exact .inr ⟨_, by omega, g', j + 1, .inl ⟨hA', by omega, rfl⟩⟩
    · exact .inl ⟨g', .inl ⟨hA', by omega⟩⟩

/-- The blocks' head with `n` rows left in the window. -/
def BlocksI (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (n : Nat) (st : MachineState) : Prop :=
  ∃ g, AtR k S m0 k142 (QK R fullPairs index identity eq values m0) g st ∧ n = hi R fullPairs index - (g 60).toNat

/-- **The blocks' loop**: from a block's head, the final store (or a panic). -/
theorem blocks_loop (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 736 ≤ S) :
    ∀ {n : Nat} {st : MachineState}, BlocksI (k := k) (S := S) R fullPairs index identity eq values m0 n st →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        ∃ g, AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st) st := by
  refine loop _ ?_
  rintro _ _ ⟨g, hA, hn⟩
  have hlt : (g 60).toNat < hi R fullPairs index := lt_of_lt_of_le hA.p.2.pe hA.p.2.eW
  refine (block_step hp hI hS hA).bind fun _ h1 => ?_
  rcases h1 with hs | ⟨g1, ⟨hA1, hl1, -⟩ | ⟨j, hA1, hl1⟩ | hF⟩
  · exact .done _ (.inl (.inl hs))
  · exact .done _ (.inr ⟨_, by omega, g1, hA1, rfl⟩)
  · refine (runs_loop hp hI (by omega) ⟨g1, j, .inl ⟨hA1, le_rfl, rfl⟩⟩).mono fun _ ⟨g2, h2⟩ => ?_
    rcases h2 with ⟨hA2, hle⟩ | hF
    · exact .inr ⟨_, by omega, g2, hA2, rfl⟩
    · exact .inl (.inr ⟨g2, hF⟩)
  · exact .done _ (.inl (.inr ⟨g1, hF⟩))

/-- The contract's outcome: the return with the message `M` at RDI, or a panic. -/
def RmsOut (S : Nat) (m0 : MachineData) (M : Msg) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    TaskPost S [(reg m0 .rdi, 96)] (fun d ↦ MsgAt d (reg m0 .rdi) M) m0 st.data) ∨ AtStop st

/-- **`round_message_scalar`'s window meets its contract** with 736 bytes of stack. -/
theorem rms_spec (hp : Placed code k) (hS : 736 ≤ S) : RmsSpec S := by
  intro R fullPairs identity eq values index inputs m0 hpre
  have hI := pre_inp hpre
  have hS' : 728 ≤ S := by omega
  have hl : Kraken.label! rmsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  show Eventually (step1 Host.exe) (RmsOut S m0 (rmsWindow R fullPairs identity eq values index)) _
  have fin : ∀ st, (AtStop st ∨ ∃ g, AtR k S m0 f923 (QF (rmsWindow R fullPairs identity eq values index)) g st) →
      Eventually (step1 Host.exe) (RmsOut S m0 (rmsWindow R fullPairs identity eq values index)) st := fun st h => by
    rcases h with hs | ⟨g, hA⟩
    · exact .done _ (.inr hs)
    · exact (f923_step hp hI hS' hA).mono fun _ h => .inl h
  have runs : ∀ st g, AtR k S m0 n63 (Q63 identity R fullPairs index m0) g st →
      Eventually (step1 Host.exe) (RmsOut S m0 (rmsWindow R fullPairs identity eq values index)) st :=
    fun _ _ hA => (n63_step hp hI hS' hA).bind fun _ ⟨g1, j, hA1⟩ =>
      (runs_loop hp hI hS' (pos0 := 0) ⟨g1, j, .inl ⟨hA1, Nat.zero_le _, rfl⟩⟩).bind fun st2 ⟨g2, h2⟩ => by
        rcases h2 with ⟨hA2, -⟩ | hF
        · exact (blocks_loop hp hI hS ⟨g2, hA2, rfl⟩).bind fin
        · exact fin st2 (.inr ⟨g2, hF⟩)
  have last : ∀ st g, AtR k S m0 e47 (Q47 identity R fullPairs index m0) g st →
      Eventually (step1 Host.exe) (RmsOut S m0 (rmsWindow R fullPairs identity eq values index)) st :=
    fun _ _ hA => (e47_step hp hI hS' hA).bind fun st1 ⟨g1, h1⟩ =>
      h1.elim (fun hF => fin st1 (.inr ⟨g1, hF⟩)) (runs st1 g1)
  refine (entry_step hp hI hS').bind fun _ ⟨_, hA1⟩ => ?_
  refine (s11_step hp hI hS' hA1).bind fun _ ⟨_, hA2⟩ => ?_
  refine (c18_step hp hI hS' hA2).bind fun st3 ⟨g3, h3⟩ => ?_
  rcases h3 with hF | hN | hL | hE
  · exact fin st3 (.inr ⟨g3, hF⟩)
  · exact runs st3 g3 hN
  · exact (search_loop hp hI hS' ⟨g3, hL, rfl⟩).bind fun st4 ⟨g4, hE⟩ => last st4 g4 hE
  · exact last st3 g3 hE

end

#guard_axioms rms_spec

end ProverAsm.Bus.X64.Rms
