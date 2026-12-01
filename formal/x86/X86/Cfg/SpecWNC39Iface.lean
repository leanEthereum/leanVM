module

public import X86.Pilot.NC39Iface
public import X86.Cfg.SpecWX

/-!
# `eq_sums`' fold block task, every step's writes confined: the steps and their composition

`NC39Iface` over the machine's step with the allocator (`SpecWX Alloc.Reg`): one proposition per step over
`wstepX Alloc.Reg (Wt m)`, `Wt m` the outputs of the range, the stack (with the allocator's window) and the bytes
not data memory at the entry (the vectors' blocks, which `malloc` makes); the contract from them by the same loops.
-/

namespace X86.Pilot.NC39Iface

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- What every step may write: the outputs of the range, the stack, the bytes not data memory at the entry. -/
def Wt (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (24 * (eOf m - sOf m)) q ∨ InRange (T m) (stack + 408) q ∨ m.dmem.get? q = none

/-- The entry: the return on an empty range, else block `s`'s head. -/
def EntryOkW (k : Nat) : Prop :=
  ∀ m, Pre m → Eventually (wstepX Alloc.Reg (Wt m)) (fun st => Ret m st ∨ H22 k m (sOf m) st) ⟨m, Host.addrOf k⟩

/-- The block head to `malloc`'s return, or past it to 60 for an empty vector (dangling 8). -/
def H22OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b st, H22 k m b st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (∃ p, A40 k m b p st') ∨ A60 k m b (BitVec.ofNat 64 8) st') st

/-- Back from `malloc`, through `memset`. -/
def A40OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A40 k m b p st → Eventually (wstepX Alloc.Reg (Wt m)) (A60 k m b p) st

/-- Through `block`. -/
def A60OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A60 k m b p st → Eventually (wstepX Alloc.Reg (Wt m)) (A68 k m b p) st

/-- Back from `block`: the store on an empty block, else the first fold index. -/
def A68OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A68 k m b p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => O254 k m b p st' ∨ I83 k m b (loB m b) p st') st

/-- A fold index's head: its end when it has no rows, else its first row. -/
def I83OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i p st, I83 k m b i p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => E79 k m b i p st' ∨ H109 k m b i (h0 m i) p st') st

/-- A fold index's end: the store after the last, else the next. -/
def E79OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i p st, E79 k m b i p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => O254 k m b p st' ∨ I83 k m b (i + 1) p st') st

/-- A row's head to its first column's test. -/
def H109OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h p st, H109 k m b i h p st → Eventually (wstepX Alloc.Reg (Wt m)) (T132 k m b i h 0 p) st

/-- A column's test: past the last column, the fold index's end or the next row; else the column's turn. -/
def T132OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, T132 k m b i h t p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st' ∨ T135 k m b i h t
        p st') st

/-- A column's turn: skipped when it ends before `z0`, else its first term, or `field::mul` with no terms. -/
def T135OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, T135 k m b i h t p st →
    Eventually (wstepX Alloc.Reg (Wt m))
      (fun st' => T132 k m b i h (t + 1) p st' ∨ T160 k m b i h t 0 p st' ∨ A244 k m b i h t p st') st

/-- A term: the next, or after the last the reduction and `field::mul`. -/
def T160OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t j p st, T160 k m b i h t j p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => T160 k m b i h t (j + 1) p st' ∨ A244 k m b i h t p st') st

/-- Back from `field::mul`: the slot updated, the next column's test. -/
def A244OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, A244 k m b i h t p st → Eventually (wstepX Alloc.Reg (Wt m)) (T132 k m b i h (t + 1) p)
      st

/-- The store of `out[b]`: the next block's head, or the return. -/
def O254OkW (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, O254 k m b p st → Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => H22 k m (b + 1) st' ∨ Ret m
      st') st

/-- Every step. -/
structure StepsW (k : Nat) : Prop where
  entry : EntryOkW k
  h22 : H22OkW k
  a40 : A40OkW k
  a60 : A60OkW k
  a68 : A68OkW k
  i83 : I83OkW k
  e79 : E79OkW k
  h109 : H109OkW k
  t132 : T132OkW k
  t135 : T135OkW k
  t160 : T160OkW k
  a244 : A244OkW k
  o254 : O254OkW k

section loops
variable {k : Nat} (hs : StepsW k) {m : MachineData} (hpre : Pre m)
include hs hpre

/-- **The terms loop**. -/
theorem termsW {b i h t j : Nat} {p : BitVec 64} (st : MachineState) (hT : T160 k m b i h t j p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (A244 k m b i h t p) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := A244 k m b i h t p) (fun n st => ∃ j, T160 k m b i h t j p st ∧ n =
      cnt m h t - j)
    (fun _ st ⟨j, hT, hn⟩ => Eventually.monoWX (hs.t160 m hpre b i h t j p st hT) fun _ hj => hj.elim
      (fun hT' => .inr ⟨cnt m h t - (j + 1), by have := hT.j2; omega, j + 1, hT', rfl⟩) .inl) ⟨j, hT, rfl⟩

/-- **The columns loop**: from slot `t`'s test, the fold index's end or the next row. -/
theorem colsW {b i h t : Nat} {p : BitVec 64} (st : MachineState) (hT : T132 k m b i h t p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st') st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st')
    (fun n st => ∃ t, T132 k m b i h t p st ∧ n = nz m + 1 - t)
    (fun n st ⟨t, hT, hn⟩ => Eventually.bindWX (hs.t132 m hpre b i h t p st hT) fun st1 h1 => by
      subst hn
      rcases h1 with h1 | h1 | h1
      · exact .done _ (.inl (.inl h1))
      · exact .done _ (.inl (.inr h1))
      · have ht := h1.t2
        have ht2 := hT.t2
        refine Eventually.bindWX (hs.t135 m hpre b i h t p st1 h1) fun st2 h2 => ?_
        have next : ∀ st3, T132 k m b i h (t + 1) p st3 →
            (E79 k m b i p st3 ∨ H109 k m b i (h + 1) p st3) ∨
              ∃ n' < nz m + 1 - t, ∃ t', T132 k m b i h t' p st3 ∧ n' = nz m + 1 - t' :=
          fun st3 h3 => .inr ⟨nz m + 1 - (t + 1), by omega, t + 1, h3, rfl⟩
        rcases h2 with h2 | h2 | h2
        · exact .done _ (next _ h2)
        · exact Eventually.bindWX (termsW hs hpre st2 h2) fun st3 h3 =>
            Eventually.monoWX (hs.a244 m hpre b i h t p st3 h3) next
        · exact Eventually.monoWX (hs.a244 m hpre b i h t p st2 h2) next) ⟨t, hT, rfl⟩

/-- **The rows loop**: from row `h`'s head, the fold index's end. -/
theorem rowsW {b i h : Nat} {p : BitVec 64} (st : MachineState) (hH : H109 k m b i h p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (E79 k m b i p) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := E79 k m b i p) (fun n st => ∃ h, H109 k m b i h p st ∧ n = h1 m i - h)
    (fun _ st ⟨h, hH, hn⟩ => Eventually.bindWX (hs.h109 m hpre b i h p st hH) fun st1 hT1 =>
      Eventually.monoWX (colsW hs hpre st1 hT1) fun _ h2 => h2.elim .inl
        (fun hH' => .inr ⟨h1 m i - (h + 1), by have := hH.hc.hlt; omega, h + 1, hH', rfl⟩)) ⟨h, hH, rfl⟩

/-- **The fold indices loop**: from fold index `i`'s head, the store. -/
theorem foldsW {b i : Nat} {p : BitVec 64} (st : MachineState) (hI : I83 k m b i p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (O254 k m b p) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := O254 k m b p) (fun n st => ∃ i, I83 k m b i p st ∧ n = hiB m b - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.bindWX (hs.i83 m hpre b i p st hI) fun st1 h1 =>
      Eventually.bindWX (h1.elim (fun hE => .done _ hE) (rowsW hs hpre st1)) fun st2 hE =>
        Eventually.monoWX (hs.e79 m hpre b i p st2 hE) fun _ he => he.elim .inl
          (fun hI' => .inr ⟨hiB m b - (i + 1), by have := hI.i2; omega, i + 1, hI', rfl⟩)) ⟨i, hI, rfl⟩

end loops

/-- **The contract from the steps**. -/
theorem spec_ofW {k : Nat} (hs : StepsW k) : SpecWX Alloc.Reg (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindWX (hs.entry m hpre) fun st h => h.elim (fun hR => .done _ hR) fun hH => ?_
  refine Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := Ret m) (fun n st => ∃ b, H22 k m b st ∧ n = eOf m - b) (fun n
      st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨b, hH, hn⟩ := hI
  have hlt := hH.lt
  refine Eventually.bindWX (hs.h22 m hpre b st hH) fun st1 h1 => ?_
  have blk : ∀ p st2, A60 k m b p st2 → Eventually (wstepX Alloc.Reg (Wt m))
      (fun st' => Ret m st' ∨ ∃ n' < n, ∃ b', H22 k m b' st' ∧ n' = eOf m - b') st2 := fun p st2 hA =>
    Eventually.bindWX (hs.a60 m hpre b p st2 hA) fun st3 hA3 =>
      Eventually.bindWX (hs.a68 m hpre b p st3 hA3) fun st4 h4 =>
        Eventually.bindWX (h4.elim (fun hO => .done _ hO) (foldsW hs hpre st4)) fun st5 hO =>
          Eventually.monoWX (hs.o254 m hpre b p st5 hO) fun _ h5 => h5.elim
            (fun hH' => .inr ⟨eOf m - (b + 1), by omega, b + 1, hH', rfl⟩) .inl
  rcases h1 with ⟨p, hA⟩ | hA
  · exact Eventually.bindWX (hs.a40 m hpre b p st1 hA) (blk p)
  · exact blk _ st1 hA

end

end X86.Pilot.NC39Iface
