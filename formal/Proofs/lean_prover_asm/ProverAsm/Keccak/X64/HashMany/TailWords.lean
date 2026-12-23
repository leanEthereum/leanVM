module

public import ProverAsm.Keccak.X64.HashMany.TailWord.W0
public import ProverAsm.Keccak.X64.HashMany.TailWord.W1
public import ProverAsm.Keccak.X64.HashMany.TailWord.W2
public import ProverAsm.Keccak.X64.HashMany.TailWord.W3
public import ProverAsm.Keccak.X64.HashMany.TailWord.W4
public import ProverAsm.Keccak.X64.HashMany.TailWord.W5
public import ProverAsm.Keccak.X64.HashMany.TailWord.W6
public import ProverAsm.Keccak.X64.HashMany.TailWord.W7
public import ProverAsm.Keccak.X64.HashMany.TailWord.W8
public import ProverAsm.Keccak.X64.HashMany.TailWord.W9
public import ProverAsm.Keccak.X64.HashMany.TailWord.W10
public import ProverAsm.Keccak.X64.HashMany.TailWord.W11
public import ProverAsm.Keccak.X64.HashMany.TailWord.W12
public import ProverAsm.Keccak.X64.HashMany.TailWord.W13
public import ProverAsm.Keccak.X64.HashMany.TailWord.W14
public import ProverAsm.Keccak.X64.HashMany.TailWord.W15

/-!
# The tail's whole words, every word

`iter_ok`: the closed checks of each word's walk (`TailWord.W0` to `W15`, a word `c < 16` since the
tail has fewer than 136 bytes); `words_spec`: from the tail's head, the machine reaches the partial
word's head.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

public section

theorem iter_ok : ∀ c < 16, ∃ lv, walkC c = some lv ∧ iterOk c lv = true
  | 0, _ => iter_ok0
  | 1, _ => iter_ok1
  | 2, _ => iter_ok2
  | 3, _ => iter_ok3
  | 4, _ => iter_ok4
  | 5, _ => iter_ok5
  | 6, _ => iter_ok6
  | 7, _ => iter_ok7
  | 8, _ => iter_ok8
  | 9, _ => iter_ok9
  | 10, _ => iter_ok10
  | 11, _ => iter_ok11
  | 12, _ => iter_ok12
  | 13, _ => iter_ok13
  | 14, _ => iter_ok14
  | 15, _ => iter_ok15
  | c + 16, h => absurd h (by omega)

section
variable [Host] {k S : Nat} {m0 : MachineData}

/-- From word `c` of the tail's loop, the partial word's head. -/
theorem words_from {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0) :
    ∀ n c, wordsN m0 - c = n → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 48 (Out S m0) (outH m0) (twC c) (TwP c m0) g st → NoNew m0 st.data →
      Eventually tr (fun st' =>
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) partC (PartP m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 30 = g 30) st
  | n, c, hn, g, st, hA, hnn => by
    have hcw : c < wordsN m0 := hA.p.2.2.2.choose_spec.2.1
    have hc16 : c < 16 := by unfold wordsN at hcw; omega
    obtain ⟨lv, hw, hok⟩ := iter_ok c hc16
    refine (word_step hR hp hpre hw hok hA hnn).bindR fun st' h => ?_
    rcases h with ⟨g', h, hn', he⟩ | h
    · match n, hn with
      | 0, hn => exact absurd hn (by omega)
      | n + 1, hn =>
        exact (words_from hR hp hpre n (c + 1) (by omega) h hn').monoR fun _ ⟨g'', h, hn'', he'⟩ =>
          ⟨g'', h, hn'', he'.trans he⟩
    · exact .done _ h

/-- **The tail's whole words**: from the tail's head, the partial word's head. -/
theorem words_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (outH m0) tailC (TailP m0) g st)
    (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) partC (PartP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30) st :=
  (tail_spec hR hp hpre hA hn).bindR fun _ h => h.elim
    (fun ⟨_, h, hn', he⟩ => (words_from hR hp hpre _ 0 rfl h hn').monoR
      fun _ ⟨g'', h, hn'', he'⟩ => ⟨g'', h, hn'', he'.trans he⟩) (fun h => .done _ h)

end

end

end ProverAsm.Keccak.X64.HashMany
