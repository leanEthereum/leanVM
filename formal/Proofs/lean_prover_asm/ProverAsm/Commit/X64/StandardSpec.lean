module

public import ProverAsm.Commit.X64.StandardTablesLoop
public import ProverAsm.Contract.Commit.Standard

/-!
# `standard`'s contract, from its parts

`standard_run`: from the entry, the run reaches `standard`'s return with `StandardPost`, or a stop entry; the steps
`entry_ok`, `fill_ok`, `alloc2_ok`, `copy_ok`, `rows_ok`, `scale_ok`, `alloc3_ok`, the tables' loop
(`tables_loop`), `epilogue_ok`. `standard_spec`: `StandardSpec` from it.

What is taken as hypotheses: the callees' contracts (`malloc`, `memcpy`, `memset` and `F64::inv` with `Sc` bytes of
stack, `free` with the entry's), and that `FROBENIUS`'s bytes as the statement states them (`frobeniusBytes`, which
`rodata.sh --check` compares with the assembly's data) are the words `F64::inv`'s contract reads (`FrobWords`, a
closed fact about two lists). The rest of the entry's facts (`EntryFacts`) come from `StandardPre`
(`entryFacts_of_pre`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverX64V3Clmul.Field.Inv

@[expose] public section

section
variable [Kraken.Labels]

/-- What the statement's next round adds to `StandardPre`: the direction flag clear and RSP `8` modulo `16` at the
entry, as the System V ABI has them, and `FROBENIUS` (`FrobEntry`). -/
def EntryFacts (σ : RtState) (S : Nat) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ FrobEntry σ S m

/-- **`FROBENIUS`'s bytes are its words**: memory holding the statement's `frobeniusBytes` at `a` holds there the
three tables of words `F64::inv`'s contract reads (`FrobeniusAt`). -/
def FrobWords : Prop := ∀ (d : DataMem) (a : BitVec 64),
  BytesAt d a ProverAsm.Statement.Commit.X64.frobeniusBytes → FrobeniusAt d a

/-- **The entry's facts from `StandardPre`**: its direction flag and RSP's alignment, and `FROBENIUS` at its label,
off the stack, none of the runtime's and apart from the result (`StandardPre.frob`), its words by `FrobWords`. -/
theorem entryFacts_of_pre (hw : FrobWords) {rt : Runtime} {S : Nat} {σ : RtState} {dim : Nat} {m : MachineData}
    (h : StandardPre rt S σ dim m) : EntryFacts σ S m := by
  obtain ⟨hb, hbuf, hown, hap⟩ := ProverAsm.Contract.Commit.Standard.StandardPre.frob h
  exact ⟨h.1, h.2.1, hw _ _ hb, hbuf, hown, hap⟩

variable [Host]

/-- **The tables' loop**, from the tables' block (`AtB49`) to the return's block (`AtB127`) or a stop entry. -/
def TablesLoop (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) : Prop :=
  ∀ σ B P T st, AtB49 k rt S σ0 dim m0 σ B P T st →
    Eventually (step1 Host.exe) (fun s => (∃ σ', AtB127 k rt S σ0 dim m0 σ' B P T s) ∨ AtStop s) st

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData}

/-- **The tables' loop**: row after row from `b49` to the return's block. -/
theorem tables_loop (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hms : MemsetSpec Sc) (hmc : MemcpySpec Sc) : TablesLoop k rt S σ0 dim m0 := fun σ B P T _ h =>
  (b49_ok hp c h).bind fun _ hR => Sym.loop (fun n s => ∃ i, n = dim - i ∧ RH k rt S σ0 dim m0 σ B P T i s)
    (fun _ _ ⟨i, hn, hI⟩ => (row_ok hp c hSc hms hmc hI).mono fun _ h' => h'.elim
      (fun hR' => .inr ⟨_, by have := hI.lt; omega, i + 1, rfl, hR'⟩) fun h127 => .inl (.inl ⟨σ, h127⟩))
    ⟨0, rfl, hR⟩

/-- **`standard`'s run** from its entry: its return with `StandardPost`, or a stop entry. -/
theorem standard_run (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hSi : invStack ≤ Sc) (hmal : MallocSpec rt Sc) (hmc : MemcpySpec Sc) (hms : MemsetSpec Sc)
    (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hfree : FreeSpec rt S) (hf : FrobEntry σ0 S m0) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      StandardPost rt S σ0 dim m0 st.data) ∨ AtStop st) ⟨m0, Kraken.label! standardLabel⟩ := by
  have stop : ∀ {s}, AtStop s → Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ StandardPost rt S σ0 dim m0 st.data) ∨ AtStop st) s :=
    fun h => .done _ (.inr h)
  refine entry_ok hp c hmal hSc fun st σ h1 => (fill_ok hp c h1).bind fun s hs => hs.elim (fun h18 => ?_) stop
  refine (alloc2_ok hp c hmal hSc h18).bind fun s ⟨σ', h2⟩ => (copy_ok hp c hmc hSc h2).bind fun s hs =>
    hs.elim (fun ⟨P, h26⟩ => ?_) stop
  refine (rows_ok hp c h26).bind fun s h41 => (scale_ok hp c hinv hf (by omega) h41).bind fun s h47 =>
    (alloc3_ok hp c hmal hSc h47).bind fun s hs => hs.elim (fun ⟨σ'', T, h49⟩ => ?_) stop
  exact (tables_loop hp c hSc hms hmc _ _ _ _ _ h49).bind fun s hs => hs.elim
    (fun ⟨_, h127⟩ => (epilogue_ok hp c hfree h127).mono fun _ h => .inl h) stop

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`standard`'s contract**, from the callees' contracts and `FROBENIUS`'s words (`FrobWords`). -/
theorem standard_spec (hp : Placed code k) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hSi : invStack ≤ Sc)
    (hmal : MallocSpec rt Sc) (hmc : MemcpySpec Sc) (hms : MemsetSpec Sc)
    (hinv : Spec (Kraken.label! invLabel) InvPre InvPost) (hfree : FreeSpec rt S) (hw : FrobWords) :
    StandardSpec rt S := by
  intro σ dim m hpre
  obtain ⟨hdf, hal, hf⟩ := entryFacts_of_pre hw hpre
  exact standard_run hp ⟨StdPre.of_pre hpre, hdf, hal, by omega⟩ hSc hSi hmal hmc hms hinv hfree hf

end

end

end ProverAsm.Commit.X64.Standard
