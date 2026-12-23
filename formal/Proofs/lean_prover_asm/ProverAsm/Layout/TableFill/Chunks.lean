module

public import Elf.X64.Sym.Cfg.Call2

/-!
# A call's edge check in pieces

`callOk2` checks every word of the cut after a call against the call's leaf; for a cut of hundreds of words (a fill's
padding block) one kernel check of it runs out of memory. `callOk2_of_chunks` takes the check of the words in pieces of
`n` (`chunk n i`), each its own theorem, and the rest of the check (`callRest`) apart.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Piece `i` of `n` elements of `l`. -/
def chunk {α : Type} (n i : Nat) (l : List α) : List α := (l.drop (n * i)).take n

/-- `l.all f` from its pieces' (`k` pieces of `n` cover `l`). -/
theorem all_of_chunks {α : Type} {f : α → Bool} {l : List α} (n k : Nat) (hl : l.length ≤ n * k)
    (h : ∀ i < k, (chunk n i l).all f = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; rw [Nat.zero_mul] at hl; omega
  have hjk : j < k * n := by rw [Nat.mul_comm]; omega
  have hi : j / n < k := (Nat.div_lt_iff_lt_mul hn).2 hjk
  have hm : j % n < n := Nat.mod_lt _ hn
  have hd : n * (j / n) + j % n = j := Nat.div_add_mod j n
  have hlen : j % n < (chunk n (j / n) l).length := by
    simp only [chunk, List.length_take, List.length_drop]
    omega
  have := List.all_eq_true.mp (h (j / n) hi) _ (List.getElem_mem hlen)
  simpa only [chunk, List.getElem_take, List.getElem_drop, hd] using this

/-- `callOk2` but its words' check. -/
def callRest (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  let ex := exOf res resM
  σ.all (fun q => decide (18 ≤ q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (cregOk2 σ res ex A.toCut B.toCut S) && B.vregs.isEmpty &&
    inherits σ ex A.toCut B.toCut p && roOk σ ex A.toCut B.toCut p && writesWithin S lim &&
    bornOk σ ex A B p && labelsOk σ ex A B && newDirty B p && newRw B p

/-- **`callOk2` in pieces**: the rest of the check, and the words `k` pieces of `n` at a time. -/
theorem callOk2_of_chunks {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {S : SState} {lim clim cp : List (Nat × Nat × Nat)} (n k : Nat)
    (hl : B.words.length ≤ n * k) (hr : callRest σ res resM A B p S lim = true)
    (hw : ∀ i < k, (chunk n i B.words).all (cwordOk2 σ res resM A.toCut B.toCut S clim cp p) = true) :
    callOk2 σ res resM A B p S lim clim cp = true := by
  have h := all_of_chunks n k hl hw
  simp only [callRest, Bool.and_eq_true] at hr
  simp only [callOk2, Bool.and_eq_true]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hr
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

end

end ProverAsm.Layout.TableFill
