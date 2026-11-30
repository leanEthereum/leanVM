module

public import X86.Pilot.NC39Defs

/-!
# `eq_sums`' fold block task: the steps and their composition

One proposition per step between the cuts of `NC39Defs` (each a walk, joined at a call by the callee's contract),
and the contract from them by the loops: blocks (`H22`, over `e - b`), fold indices (`I83`, over `hi - i`), rows
(`H109`, over `h1 - h`), columns (`T132`, over `nz - t`), terms (`T160`, over `cnt - j`).
-/

namespace X86.Pilot.NC39Iface

open X86.Sym X86.Code.F.New_call_39 X86.Pilot.NC39Model

@[expose] public section

variable [AllocModel] [XHost]

/-- The entry: the return on an empty range, else block `s`'s head. -/
def EntryOk (k : Nat) : Prop :=
  ∀ m, Pre m → Eventually (stepX) (fun st => Ret m st ∨ H22 k m (sOf m) st) ⟨m, Host.addrOf k⟩

/-- The block head to `malloc`'s return, or past it to 60 for an empty vector (dangling 8). -/
def H22Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b st, H22 k m b st →
    Eventually (stepX) (fun st' => (∃ p, A40 k m b p st') ∨ A60 k m b (BitVec.ofNat 64 8) st') st

/-- Back from `malloc`, through `memset`. -/
def A40Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A40 k m b p st → Eventually (stepX) (A60 k m b p) st

/-- Through `block`. -/
def A60Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A60 k m b p st → Eventually (stepX) (A68 k m b p) st

/-- Back from `block`: the store on an empty block, else the first fold index. -/
def A68Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A68 k m b p st →
    Eventually (stepX) (fun st' => O254 k m b p st' ∨ I83 k m b (loB m b) p st') st

/-- A fold index's head: its end when it has no rows, else its first row. -/
def I83Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i p st, I83 k m b i p st →
    Eventually (stepX) (fun st' => E79 k m b i p st' ∨ H109 k m b i (h0 m i) p st') st

/-- A fold index's end: the store after the last, else the next. -/
def E79Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i p st, E79 k m b i p st →
    Eventually (stepX) (fun st' => O254 k m b p st' ∨ I83 k m b (i + 1) p st') st

/-- A row's head to its first column's test. -/
def H109Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h p st, H109 k m b i h p st → Eventually (stepX) (T132 k m b i h 0 p) st

/-- A column's test: past the last column, the fold index's end or the next row; else the column's turn. -/
def T132Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, T132 k m b i h t p st →
    Eventually (stepX) (fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st' ∨ T135 k m b i h t p st') st

/-- A column's turn: skipped when it ends before `z0`, else its first term, or `field::mul` with no terms. -/
def T135Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, T135 k m b i h t p st →
    Eventually (stepX)
      (fun st' => T132 k m b i h (t + 1) p st' ∨ T160 k m b i h t 0 p st' ∨ A244 k m b i h t p st') st

/-- A term: the next, or after the last the reduction and `field::mul`. -/
def T160Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t j p st, T160 k m b i h t j p st →
    Eventually (stepX) (fun st' => T160 k m b i h t (j + 1) p st' ∨ A244 k m b i h t p st') st

/-- Back from `field::mul`: the slot updated, the next column's test. -/
def A244Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, A244 k m b i h t p st → Eventually (stepX) (T132 k m b i h (t + 1) p) st

/-- The store of `out[b]`: the next block's head, or the return. -/
def O254Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, O254 k m b p st → Eventually (stepX) (fun st' => H22 k m (b + 1) st' ∨ Ret m st') st

/-- Every step. -/
structure Steps (k : Nat) : Prop where
  entry : EntryOk k
  h22 : H22Ok k
  a40 : A40Ok k
  a60 : A60Ok k
  a68 : A68Ok k
  i83 : I83Ok k
  e79 : E79Ok k
  h109 : H109Ok k
  t132 : T132Ok k
  t135 : T135Ok k
  t160 : T160Ok k
  a244 : A244Ok k
  o254 : O254Ok k

section loops
variable {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m)
include hs hpre

/-- **The terms loop**. -/
theorem terms {b i h t j : Nat} {p : BitVec 64} (st : MachineState) (hT : T160 k m b i h t j p st) :
    Eventually (stepX) (A244 k m b i h t p) st :=
  Sym.loop (Q := A244 k m b i h t p) (fun n st => ∃ j, T160 k m b i h t j p st ∧ n = cnt m h t - j)
    (fun _ st ⟨j, hT, hn⟩ => Eventually.mono (hs.t160 m hpre b i h t j p st hT) fun _ hj => hj.elim
      (fun hT' => .inr ⟨cnt m h t - (j + 1), by have := hT.j2; omega, j + 1, hT', rfl⟩) .inl) ⟨j, hT, rfl⟩

/-- **The columns loop**: from slot `t`'s test, the fold index's end or the next row. -/
theorem cols {b i h t : Nat} {p : BitVec 64} (st : MachineState) (hT : T132 k m b i h t p st) :
    Eventually (stepX) (fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st') st :=
  Sym.loop (Q := fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st')
    (fun n st => ∃ t, T132 k m b i h t p st ∧ n = nz m + 1 - t)
    (fun n st ⟨t, hT, hn⟩ => Eventually.bind (hs.t132 m hpre b i h t p st hT) fun st1 h1 => by
      subst hn
      rcases h1 with h1 | h1 | h1
      · exact .done _ (.inl (.inl h1))
      · exact .done _ (.inl (.inr h1))
      · have ht := h1.t2
        have ht2 := hT.t2
        refine Eventually.bind (hs.t135 m hpre b i h t p st1 h1) fun st2 h2 => ?_
        have next : ∀ st3, T132 k m b i h (t + 1) p st3 →
            (E79 k m b i p st3 ∨ H109 k m b i (h + 1) p st3) ∨
              ∃ n' < nz m + 1 - t, ∃ t', T132 k m b i h t' p st3 ∧ n' = nz m + 1 - t' :=
          fun st3 h3 => .inr ⟨nz m + 1 - (t + 1), by omega, t + 1, h3, rfl⟩
        rcases h2 with h2 | h2 | h2
        · exact .done _ (next _ h2)
        · exact Eventually.bind (terms hs hpre st2 h2) fun st3 h3 =>
            Eventually.mono (hs.a244 m hpre b i h t p st3 h3) next
        · exact Eventually.mono (hs.a244 m hpre b i h t p st2 h2) next) ⟨t, hT, rfl⟩

/-- **The rows loop**: from row `h`'s head, the fold index's end. -/
theorem rows {b i h : Nat} {p : BitVec 64} (st : MachineState) (hH : H109 k m b i h p st) :
    Eventually (stepX) (E79 k m b i p) st :=
  Sym.loop (Q := E79 k m b i p) (fun n st => ∃ h, H109 k m b i h p st ∧ n = h1 m i - h)
    (fun _ st ⟨h, hH, hn⟩ => Eventually.bind (hs.h109 m hpre b i h p st hH) fun st1 hT1 =>
      Eventually.mono (cols hs hpre st1 hT1) fun _ h2 => h2.elim .inl
        (fun hH' => .inr ⟨h1 m i - (h + 1), by have := hH.hc.hlt; omega, h + 1, hH', rfl⟩)) ⟨h, hH, rfl⟩

/-- **The fold indices loop**: from fold index `i`'s head, the store. -/
theorem folds {b i : Nat} {p : BitVec 64} (st : MachineState) (hI : I83 k m b i p st) :
    Eventually (stepX) (O254 k m b p) st :=
  Sym.loop (Q := O254 k m b p) (fun n st => ∃ i, I83 k m b i p st ∧ n = hiB m b - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.bind (hs.i83 m hpre b i p st hI) fun st1 h1 =>
      Eventually.bind (h1.elim (fun hE => .done _ hE) (rows hs hpre st1)) fun st2 hE =>
        Eventually.mono (hs.e79 m hpre b i p st2 hE) fun _ he => he.elim .inl
          (fun hI' => .inr ⟨hiB m b - (i + 1), by have := hI.i2; omega, i + 1, hI', rfl⟩)) ⟨i, hI, rfl⟩

end loops

/-- **The contract from the steps**. -/
theorem spec_of {k : Nat} (hs : Steps k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (hs.entry m hpre) fun st h => h.elim (fun hR => .done _ hR) fun hH => ?_
  refine Sym.loop (Q := Ret m) (fun n st => ∃ b, H22 k m b st ∧ n = eOf m - b) (fun n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨b, hH, hn⟩ := hI
  have hlt := hH.lt
  refine Eventually.bind (hs.h22 m hpre b st hH) fun st1 h1 => ?_
  have blk : ∀ p st2, A60 k m b p st2 → Eventually (stepX)
      (fun st' => Ret m st' ∨ ∃ n' < n, ∃ b', H22 k m b' st' ∧ n' = eOf m - b') st2 := fun p st2 hA =>
    Eventually.bind (hs.a60 m hpre b p st2 hA) fun st3 hA3 =>
      Eventually.bind (hs.a68 m hpre b p st3 hA3) fun st4 h4 =>
        Eventually.bind (h4.elim (fun hO => .done _ hO) (folds hs hpre st4)) fun st5 hO =>
          Eventually.mono (hs.o254 m hpre b p st5 hO) fun _ h5 => h5.elim
            (fun hH' => .inr ⟨eOf m - (b + 1), by omega, b + 1, hH', rfl⟩) .inl
  rcases h1 with ⟨p, hA⟩ | hA
  · exact Eventually.bind (hs.a40 m hpre b p st1 hA) (blk p)
  · exact blk _ st1 hA

end

end X86.Pilot.NC39Iface
