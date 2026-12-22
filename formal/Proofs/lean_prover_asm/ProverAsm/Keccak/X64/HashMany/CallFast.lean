module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# A faster form of `callOk2` for the kernel

`callOk2` checks each kept word of the target cut byte by byte (`wordOk`: `findWrite` from the leaf's
newest write, at every byte). `callOkF` checks each such word once, as `edgeOkF` does: the newest
write overlapping it (`overlapS`, raw `Nat` tests) must cover it from its start with its value.

- `callOk2_of_callOkF`: the fast check implies `callOk2`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `wordOk` with one overlap search for the word. -/
def wordOkX (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState) (w : Write) : Bool :=
  match rmap σ ex A B w.r, tsub σ ex A B w.v with
  | some r', some v => decide (w.off + w.n ≤ sizeAt A r') &&
      match overlapS r' w.off w.n S with
      | some u => Nat.beq u.off w.off && Nat.ble w.n u.n && u.v == v
      | none => false
  | _, _ => false

/-- `cwordOk2` with `wordOkX` for a kept word. -/
def cwordOkF (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut)
    (S : SState) (clim cp : List (Nat × Nat × Nat)) (p : Nat) (w : Write) : Bool :=
  (decide (w.r < p) && decide (w.off + w.n ≤ sizeAt B w.r) && wordOkX σ (exOf res resM) A B S w &&
    match rmap σ (exOf res resM) A B w.r with
    | some r' => avoid A r' w.off (w.off + w.n) clim
    | none => false) ||
  (decide (p ≤ w.r) && copyWord σ (exOf res resM) A B S cp w) || resWord σ (exOf res resM) res resM A B p w

/-- `callOk2` with the words by `cwordOkF`. -/
def callOkF (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2) (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat))
    (cp : List (Nat × Nat × Nat)) : Bool :=
  let ex := exOf res resM
  σ.all (fun q => decide (18 ≤ q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (cregOk2 σ res ex A.toCut B.toCut S) && B.vregs.isEmpty &&
    B.words.all (cwordOkF σ res resM A.toCut B.toCut S clim cp p) &&
    inherits σ ex A.toCut B.toCut p && roOk σ ex A.toCut B.toCut p && writesWithin S lim &&
    bornOk σ ex A B p && labelsOk σ ex A B && newDirty B p && newRw B p

end

public section

theorem wordOk_of_wordOkX {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut} {S : SState} {w : Write}
    (h : wordOkX σ ex A B S w = true) : wordOk σ ex A B S w = true := by
  unfold wordOkX at h
  unfold wordOk
  split at h
  · rename_i r' v h1 h2
    simp only [h1, h2]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨hsz, hw⟩ := h
    refine ⟨hsz, List.all_eq_true.mpr fun i hi => ?_⟩
    rw [List.mem_range] at hi
    split at hw
    · rename_i u hu
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq] at hw
      obtain ⟨⟨hoff, hn⟩, hv⟩ := hw
      rw [overlapS_eq] at hu
      rw [findWrite_some hu (by omega) (by omega) (by omega), hv, hoff, Nat.add_sub_cancel_left]
      exact beq_self_eq_true _
    · cases hw
  · cases h

theorem cwordOk2_of_cwordOkF {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut} {S : SState} {clim cp : List (Nat × Nat × Nat)} {p : Nat}
    {w : Write} (h : cwordOkF σ res resM A B S clim cp p w = true) :
    cwordOk2 σ res resM A B S clim cp p w = true := by
  unfold cwordOkF at h
  unfold cwordOk2
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | h) | h
  · exact .inl (.inl ⟨⟨⟨h1, h2⟩, wordOk_of_wordOkX h3⟩, h4⟩)
  · exact .inl (.inr h)
  · exact .inr h

/-- **The fast check implies `callOk2`.** -/
theorem callOk2_of_callOkF {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {S : SState}
    {lim clim cp : List (Nat × Nat × Nat)} (h : callOkF σ res resM A B p S lim clim cp = true) :
    callOk2 σ res resM A B p S lim clim cp = true := by
  unfold callOkF at h
  unfold callOk2
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
    List.all_eq_true.mpr fun w hw => cwordOk2_of_cwordOkF (List.all_eq_true.mp h5 w hw)⟩, h6⟩, h7⟩,
    h8⟩, h9⟩, h10⟩, h11⟩, h12⟩

end

end ProverAsm.Keccak.X64.HashMany
