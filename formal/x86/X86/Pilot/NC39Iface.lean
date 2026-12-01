module

public import X86.Pilot.NC39Defs

/-!
# `eq_sums`' fold block task: the steps and their composition

One proposition per step between the cuts of `NC39Defs` (each a walk, joined at a call by the callee's contract),
each keeping the registry at the entry's data memory (`EvL`), and the contract from them by the loops: blocks (`H22`,
over `e - b`), fold indices (`I83`, over `hi - i`), rows (`H109`, over `h1 - h`), columns (`T132`, over `nz - t`),
terms (`T160`, over `cnt - j`).
-/

namespace X86.Pilot.NC39Iface

open X86.Sym X86.AllocModel X86.Code.F.New_call_08289a04 X86.Pilot.NC39Model

@[expose] public section

variable [AllocModel] [XHostV]

/-! ## The registry -/

/-- The registry at the entry's data memory: as in `d`, in `d'`. -/
def Lv (m : MachineData) (d d' : DataMem) : Prop := ∀ q, (m.dmem.get? q).isSome → live d' q = live d q

omit [XHostV] in
theorem Lv.refl {m : MachineData} {d : DataMem} : Lv m d d := fun _ _ => rfl

omit [XHostV] in
theorem Lv.trans {m : MachineData} {d1 d2 d3 : DataMem} (h1 : Lv m d1 d2) (h2 : Lv m d2 d3) : Lv m d1 d3 :=
  fun q hq => (h2 q hq).trans (h1 q hq)

omit [XHostV] in
theorem Lv.all {m : MachineData} {d d' : DataMem} (h : ∀ q, live d' q = live d q) : Lv m d d' := fun q _ => h q

/-- `P` reached, the registry at the entry's data memory as at `st`. -/
abbrev EvL (m : MachineData) (P : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (stepX) (fun st' => P st' ∧ Lv m st.data.dmem st'.data.dmem) st

theorem EvL.bind {m : MachineData} {P Q : MachineState → Prop} {st : MachineState} (h : EvL m P st)
    (k : ∀ st', P st' → EvL m Q st') : EvL m Q st :=
  Eventually.bind h fun st' ⟨hp, hl⟩ => Eventually.mono (k st' hp) fun _ ⟨hq, hl'⟩ => ⟨hq, hl.trans hl'⟩

theorem EvL.mono {m : MachineData} {P Q : MachineState → Prop} {st : MachineState} (h : EvL m P st)
    (k : ∀ st', P st' → Q st') : EvL m Q st :=
  Eventually.mono h fun _ ⟨hp, hl⟩ => ⟨k _ hp, hl⟩

theorem EvL.done {m : MachineData} {P : MachineState → Prop} {st : MachineState} (h : P st) : EvL m P st :=
  Eventually.done _ ⟨h, Lv.refl⟩

/-- `Sym.loop`, the registry carried. -/
theorem EvL.loop {m : MachineData} {Q : MachineState → Prop} (I : Nat → MachineState → Prop)
    (step : ∀ n st, I n st → EvL m (fun st' => Q st' ∨ ∃ n' < n, I n' st') st) {n : Nat} {st : MachineState}
    (h : I n st) : EvL m Q st :=
  Sym.loop (Q := fun st' => Q st' ∧ Lv m st.data.dmem st'.data.dmem)
    (fun n st1 => I n st1 ∧ Lv m st.data.dmem st1.data.dmem)
    (fun n st1 ⟨hI, hl⟩ => Eventually.mono (step n st1 hI) fun _ ⟨h', hl'⟩ =>
      h'.elim (fun hq => .inl ⟨hq, hl.trans hl'⟩) fun ⟨n', hn', hI'⟩ => .inr ⟨n', hn', hI', hl.trans hl'⟩)
    ⟨h, Lv.refl⟩

/-! ## The steps

Each step keeps the registry at the entry's data memory (`EvL`): `malloc` changes it only at its fresh block. -/

/-- The entry: the return on an empty range, else block `s`'s head. -/
def EntryOk (k : Nat) : Prop :=
  ∀ m, Pre m → EvL m (fun st => Ret m st ∨ H22 k m (sOf m) st) ⟨m, Host.addrOf k⟩

/-- The block head to `malloc`'s return, or past it to 60 for an empty vector (dangling 8). -/
def H22Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b st, H22 k m b st →
    EvL m (fun st' => (∃ p, A40 k m b p st') ∨ A60 k m b (BitVec.ofNat 64 8) st') st

/-- Back from `malloc`, through `memset`. -/
def A40Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A40 k m b p st → EvL m (A60 k m b p) st

/-- Through `block`. -/
def A60Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A60 k m b p st → EvL m (A68 k m b p) st

/-- Back from `block`: the store on an empty block, else the first fold index. -/
def A68Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, A68 k m b p st → EvL m (fun st' => O254 k m b p st' ∨ I83 k m b (loB m b) p st') st

/-- A fold index's head: its end when it has no rows, else its first row. -/
def I83Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i p st, I83 k m b i p st →
    EvL m (fun st' => E79 k m b i p st' ∨ H109 k m b i (h0 m i) p st') st

/-- A fold index's end: the store after the last, else the next. -/
def E79Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i p st, E79 k m b i p st → EvL m (fun st' => O254 k m b p st' ∨ I83 k m b (i + 1) p st') st

/-- A row's head to its first column's test. -/
def H109Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h p st, H109 k m b i h p st → EvL m (T132 k m b i h 0 p) st

/-- A column's test: past the last column, the fold index's end or the next row; else the column's turn. -/
def T132Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, T132 k m b i h t p st →
    EvL m (fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st' ∨ T135 k m b i h t p st') st

/-- A column's turn: skipped when it ends before `z0`, else its first term, or `field::mul` with no terms. -/
def T135Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, T135 k m b i h t p st →
    EvL m (fun st' => T132 k m b i h (t + 1) p st' ∨ T160 k m b i h t 0 p st' ∨ A244 k m b i h t p st') st

/-- A term: the next, or after the last the reduction and `field::mul`. -/
def T160Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t j p st, T160 k m b i h t j p st →
    EvL m (fun st' => T160 k m b i h t (j + 1) p st' ∨ A244 k m b i h t p st') st

/-- Back from `field::mul`: the slot updated, the next column's test. -/
def A244Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b i h t p st, A244 k m b i h t p st → EvL m (T132 k m b i h (t + 1) p) st

/-- The store of `out[b]`: the next block's head, or the return. -/
def O254Ok (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ b p st, O254 k m b p st → EvL m (fun st' => H22 k m (b + 1) st' ∨ Ret m st') st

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
    EvL m (A244 k m b i h t p) st :=
  EvL.loop (Q := A244 k m b i h t p) (fun n st => ∃ j, T160 k m b i h t j p st ∧ n = cnt m h t - j)
    (fun _ st ⟨j, hT, hn⟩ => EvL.mono (hs.t160 m hpre b i h t j p st hT) fun _ hj => hj.elim
      (fun hT' => .inr ⟨cnt m h t - (j + 1), by have := hT.j2; omega, j + 1, hT', rfl⟩) .inl) ⟨j, hT, rfl⟩

/-- **The columns loop**: from slot `t`'s test, the fold index's end or the next row. -/
theorem cols {b i h t : Nat} {p : BitVec 64} (st : MachineState) (hT : T132 k m b i h t p st) :
    EvL m (fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st') st :=
  EvL.loop (Q := fun st' => E79 k m b i p st' ∨ H109 k m b i (h + 1) p st')
    (fun n st => ∃ t, T132 k m b i h t p st ∧ n = nz m + 1 - t)
    (fun n st ⟨t, hT, hn⟩ => EvL.bind (hs.t132 m hpre b i h t p st hT) fun st1 h1 => by
      subst hn
      rcases h1 with h1 | h1 | h1
      · exact EvL.done (.inl (.inl h1))
      · exact EvL.done (.inl (.inr h1))
      · have ht := h1.t2
        have ht2 := hT.t2
        refine EvL.bind (hs.t135 m hpre b i h t p st1 h1) fun st2 h2 => ?_
        have next : ∀ st3, T132 k m b i h (t + 1) p st3 →
            (E79 k m b i p st3 ∨ H109 k m b i (h + 1) p st3) ∨
              ∃ n' < nz m + 1 - t, ∃ t', T132 k m b i h t' p st3 ∧ n' = nz m + 1 - t' :=
          fun st3 h3 => .inr ⟨nz m + 1 - (t + 1), by omega, t + 1, h3, rfl⟩
        rcases h2 with h2 | h2 | h2
        · exact EvL.done (next _ h2)
        · exact EvL.bind (terms hs hpre st2 h2) fun st3 h3 =>
            EvL.mono (hs.a244 m hpre b i h t p st3 h3) next
        · exact EvL.mono (hs.a244 m hpre b i h t p st2 h2) next) ⟨t, hT, rfl⟩

/-- **The rows loop**: from row `h`'s head, the fold index's end. -/
theorem rows {b i h : Nat} {p : BitVec 64} (st : MachineState) (hH : H109 k m b i h p st) :
    EvL m (E79 k m b i p) st :=
  EvL.loop (Q := E79 k m b i p) (fun n st => ∃ h, H109 k m b i h p st ∧ n = h1 m i - h)
    (fun _ st ⟨h, hH, hn⟩ => EvL.bind (hs.h109 m hpre b i h p st hH) fun st1 hT1 =>
      EvL.mono (cols hs hpre st1 hT1) fun _ h2 => h2.elim .inl
        (fun hH' => .inr ⟨h1 m i - (h + 1), by have := hH.hc.hlt; omega, h + 1, hH', rfl⟩)) ⟨h, hH, rfl⟩

/-- **The fold indices loop**: from fold index `i`'s head, the store. -/
theorem folds {b i : Nat} {p : BitVec 64} (st : MachineState) (hI : I83 k m b i p st) :
    EvL m (O254 k m b p) st :=
  EvL.loop (Q := O254 k m b p) (fun n st => ∃ i, I83 k m b i p st ∧ n = hiB m b - i)
    (fun _ st ⟨i, hI, hn⟩ => EvL.bind (hs.i83 m hpre b i p st hI) fun st1 h1 =>
      EvL.bind (h1.elim (fun hE => EvL.done hE) (rows hs hpre st1)) fun st2 hE =>
        EvL.mono (hs.e79 m hpre b i p st2 hE) fun _ he => he.elim .inl
          (fun hI' => .inr ⟨hiB m b - (i + 1), by have := hI.i2; omega, i + 1, hI', rfl⟩)) ⟨i, hI, rfl⟩

end loops

/-- The postcondition with the registry's effect: at every address that was data memory at the entry, the registry
as at the entry. -/
def PostR (m m' : MachineData) : Prop := Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

/-- **The contract from the steps**, with the registry's effect. -/
theorem specR_of {k : Nat} (hs : Steps k) : Spec (Host.addrOf k) Pre PostR := by
  intro m hpre
  have hR : EvL m (Ret m) ⟨m, Host.addrOf k⟩ := by
    refine EvL.bind (hs.entry m hpre) fun st h => h.elim (fun hR => EvL.done hR) fun hH => ?_
    refine EvL.loop (Q := Ret m) (fun n st => ∃ b, H22 k m b st ∧ n = eOf m - b) (fun n st hI => ?_)
      ⟨_, hH, rfl⟩
    obtain ⟨b, hH, hn⟩ := hI
    have hlt := hH.lt
    refine EvL.bind (hs.h22 m hpre b st hH) fun st1 h1 => ?_
    have blk : ∀ p st2, A60 k m b p st2 → EvL m
        (fun st' => Ret m st' ∨ ∃ n' < n, ∃ b', H22 k m b' st' ∧ n' = eOf m - b') st2 := fun p st2 hA =>
      EvL.bind (hs.a60 m hpre b p st2 hA) fun st3 hA3 =>
        EvL.bind (hs.a68 m hpre b p st3 hA3) fun st4 h4 =>
          EvL.bind (h4.elim (fun hO => EvL.done hO) (folds hs hpre st4)) fun st5 hO =>
            EvL.mono (hs.o254 m hpre b p st5 hO) fun _ h5 => h5.elim
              (fun hH' => .inr ⟨eOf m - (b + 1), by omega, b + 1, hH', rfl⟩) .inl
    rcases h1 with ⟨p, hA⟩ | hA
    · exact EvL.bind (hs.a40 m hpre b p st1 hA) (blk p)
    · exact blk _ st1 hA
  exact Eventually.mono hR fun _ ⟨⟨h1, h2, h3⟩, hl⟩ => ⟨h1, h2, h3, hl⟩

/-- **The contract from the steps**. -/
theorem spec_of {k : Nat} (hs : Steps k) : Spec (Host.addrOf k) Pre Post :=
  fun m hpre => Eventually.mono (specR_of hs m hpre) fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

end

end X86.Pilot.NC39Iface
