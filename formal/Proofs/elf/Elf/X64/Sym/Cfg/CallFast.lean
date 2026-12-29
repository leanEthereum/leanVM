module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# A faster form of `callOk2` for the kernel

`callOk2` checks each word the call keeps byte by byte, as `edgeOk2` does (`Cfg.EdgeFast`). `callOkX k0` is
`callOk2` of a call that copies nothing, its kept words by one search each (`wordOkX`, `wordOkF` with the results'
ghosts `ex` excluded), every ghost of `σ` from `k0 ≥ 18`.

- `callOk2_of_callOkX`: the fast check implies `callOk2`.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `ex.contains j` by the recursors and `Nat.beq`. -/
noncomputable def exK (ex : List Nat) (j : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq j e)) ex

/-- `rmap` by `svKm` and `exK`. -/
noncomputable def rmapX (k0 : Nat) (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (r : Nat) : Option Nat :=
  match B.rs[r]? with
  | some (v, _) => bif exK ex v then none else
    match svKm k0 σ v with
    | .var u => findVar u A.rs
    | _ => none
  | none => none

/-- `tsub`, a ghost and a literal by `svKm` and `exK`. -/
noncomputable def tsubX (k0 : Nat) (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) : Sym → Option Sym
  | .var j => bif exK ex j then none else some (svKm k0 σ j)
  | .lit n => some (.lit n)
  | v => tsub σ ex A B v

/-- `wordOk` by one search for the word (`overlapS`). -/
noncomputable def wordOkX (k0 : Nat) (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState)
    (w : Write) : Bool :=
  match rmapX k0 σ ex A B w.r, tsubX k0 σ ex A B w.v with
  | some r', some v => decide (w.off + w.n ≤ sizeAt A r') &&
      match overlapS r' w.off w.n S with
      | some u => Nat.beq u.off w.off && Nat.ble w.n u.n && u.v == v
      | none => false
  | _, _ => false

/-- `cwordOk2` for a call that copies nothing, its kept words by `wordOkX`. -/
noncomputable def cwordOkX (k0 : Nat) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat))
    (resM : List (Nat × Nat × Nat)) (A B : Cut) (S : SState) (clim : List (Nat × Nat × Nat)) (p : Nat)
    (w : Write) : Bool :=
  (Nat.blt w.r p && Nat.ble (w.off + w.n) (sizeAt B w.r) && wordOkX k0 σ (exOf res resM) A B S w &&
    match rmapX k0 σ (exOf res resM) A B w.r with
    | some r' => avoid A r' w.off (w.off + w.n) clim
    | none => false) ||
  resWord σ (exOf res resM) res resM A B p w

/-- `callOk2` for a call that copies nothing, its words by `cwordOkX`, `σ`'s ghosts all from `k0 ≥ 18`. -/
noncomputable def callOkX (k0 : Nat) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat))
    (resM : List (Nat × Nat × Nat)) (A B : Cut2) (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  (Nat.ble 18 k0 && σ.all (fun q => Nat.ble k0 q.1)) && (exOf res resM).all (fun j => Nat.ble 18 j) &&
    B.regs.all (cregOk2 σ res (exOf res resM) A.toCut B.toCut S) && B.vregs.isEmpty &&
    B.words.all (cwordOkX k0 σ res resM A.toCut B.toCut S clim p) &&
    inherits σ (exOf res resM) A.toCut B.toCut p && roOk σ (exOf res resM) A.toCut B.toCut p &&
    writesWithin S lim && bornOk σ (exOf res resM) A B p && labelsOk σ (exOf res resM) A B && newDirty B p &&
    newRw B p

end

public section

theorem exK_eq (ex : List Nat) (j : Nat) : exK ex j = ex.contains j := by
  induction ex with
  | nil => rfl
  | cons e ex ih =>
    show Bool.rec (motive := fun _ => Bool) (exK ex j) true (Nat.beq j e) = _
    rw [ih, List.contains_cons, show (j == e) = Nat.beq j e from rfl]
    cases Nat.beq j e <;> rfl

theorem rmapX_eq {k0 : Nat} {σ : List (Nat × Sym)} (h : σ.all (fun q => Nat.ble k0 q.1) = true) (ex : List Nat)
    (A B : Cut) (r : Nat) : rmapX k0 σ ex A B r = rmap σ ex A B r := by
  unfold rmapX rmap
  cases B.rs[r]? with
  | none => rfl
  | some q =>
    simp only [exK_eq, svKm_eq h]
    cases ex.contains q.1
    · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      cases sv σ q.1 <;> rfl
    · rfl

theorem tsubX_eq {k0 : Nat} {σ : List (Nat × Sym)} (h : σ.all (fun q => Nat.ble k0 q.1) = true) (ex : List Nat)
    (A B : Cut) (v : Sym) : tsubX k0 σ ex A B v = tsub σ ex A B v := by
  unfold tsubX
  split
  · rename_i j
    simp only [tsub, exK_eq, svKm_eq h]
    cases ex.contains j <;> rfl
  · simp only [tsub]
  · rfl

theorem wordOk_of_wordOkX {k0 : Nat} {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut} {S : SState}
    (hk : σ.all (fun q => Nat.ble k0 q.1) = true) {w : Write} (h : wordOkX k0 σ ex A B S w = true) :
    wordOk σ ex A B S w = true := by
  unfold wordOkX at h
  unfold wordOk
  rw [rmapX_eq hk, tsubX_eq hk] at h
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

theorem cwordOk2_of_cwordOkX {k0 : Nat} {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut} {S : SState} {clim : List (Nat × Nat × Nat)} {p : Nat}
    (hk : σ.all (fun q => Nat.ble k0 q.1) = true) {w : Write} (h : cwordOkX k0 σ res resM A B S clim p w = true) :
    cwordOk2 σ res resM A B S clim [] p w = true := by
  unfold cwordOkX at h
  unfold cwordOk2
  rw [rmapX_eq hk] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hm⟩ | h
  · exact Or.inl (Or.inl ⟨⟨⟨ha, hb⟩, wordOk_of_wordOkX hk hc⟩, hm⟩)
  · exact Or.inr h

/-- **The fast call check implies `callOk2`.** -/
theorem callOk2_of_callOkX {k0 : Nat} {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {S : SState} {lim clim : List (Nat × Nat × Nat)}
    (h : callOkX k0 σ res resM A B p S lim clim = true) : callOk2 σ res resM A B p S lim clim [] = true := by
  unfold callOkX at h
  unfold callOk2
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h18, hk⟩, hx⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨List.all_eq_true.mpr fun q hq => ?_, List.all_eq_true.mpr fun j hj => ?_⟩, h2⟩, h3⟩,
    List.all_eq_true.mpr fun w hw => cwordOk2_of_cwordOkX hk (List.all_eq_true.mp h4 w hw)⟩, h5⟩, h6⟩, h7⟩, h8⟩,
    h9⟩, h10⟩, h11⟩
  · have := List.all_eq_true.mp hk q hq
    simp only [Nat.ble_eq] at h18 this
    simpa using (by omega : 18 ≤ q.1)
  · simpa using List.all_eq_true.mp hx j hj

end

end NativeRustcX64.Sym.Cfg
