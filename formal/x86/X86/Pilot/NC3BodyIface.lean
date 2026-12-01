module

public import X86.Pilot.NC3BodyCuts

/-!
# `product::polynomial`'s pool task (`New_call_3`): the fold's body from its steps

One `Prop` per step between the cuts of `NC3BodyCuts`, each for every entry state satisfying the item loop's
precondition and the body's `BP`; `Steps` collects them, and `body` joins them by the loops into
`NC3Model.BodyOk k cF BP`: the rows (`r`, `z`), the five `embed_run`s, the runs (`x`) and their packs (`q`), the 24
`map_sums`, the 192 sums chunks.
-/

namespace X86.Pilot.NC3BodyIface

open X86.Sym X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The bits: allocated on the first task, kept after. -/
def S67 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bc bp st, T67 k cF m i j d0 sp bc bp st →
    Eventually stepX (fun st' => ∃ bp', B87 k cF m i j d0 sp bp' st') st

/-- `memset` of `block`. -/
def S87 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp st, B87 k cF m i j d0 sp bp st → Eventually stepX (M93 k cF m i j d0 sp bp) st

/-- `layer.task(j)`: the division, `Layer::state`. -/
def S93 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp st, M93 k cF m i j d0 sp bp st → Eventually stepX (R127 k cF m i j d0 sp bp) st

/-- `memset` of `e`, the rows' counters. -/
def S127 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp st, R127 k cF m i j d0 sp bp st →
    Eventually stepX (H145 k cF m i j d0 sp bp 0) st

/-- Row `r`'s head to its first step. -/
def S145 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp r st, H145 k cF m i j d0 sp bp r st →
    Eventually stepX (H152 k cF m i j d0 sp bp r 0) st

/-- Step `z`'s positions. -/
def S152 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp r z st, H152 k cF m i j d0 sp bp r z st →
    Eventually stepX (H168 k cF m i j d0 sp bp r z 0) st

/-- `embed_run` number `e`, then the constants for the runs. -/
def S168 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp r z e st, H168 k cF m i j d0 sp bp r z e st →
    Eventually stepX (fun st' => H168 k cF m i j d0 sp bp r z (e + 1) st' ∨
      (e = 4 ∧ H186 k cF m i j d0 sp bp r z 0 st')) st

/-- Run `x`'s bounds check and pointers. -/
def S186 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp r z x st, H186 k cF m i j d0 sp bp r z x st →
    Eventually stepX (H218 k cF m i j d0 sp bp r z x 0) st

/-- Pack `q`: `chi`, `transpose_bits`, the store; after the last, the next run, step, row or `map_sums`. -/
def S218 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp r z x q st, H218 k cF m i j d0 sp bp r z x q st →
    Eventually stepX (fun st' => H218 k cF m i j d0 sp bp r z x (q + 1) st' ∨
      (q = 31 ∧ (H186 k cF m i j d0 sp bp r z (x + 1) st' ∨
        (x = 4 ∧ (H152 k cF m i j d0 sp bp r (z + 1) st' ∨
          (z = 7 ∧ (H145 k cF m i j d0 sp bp (r + 1) st' ∨ (r = 4 ∧ H298 k cF m i j d0 sp bp 0 st')))))))) st

/-- `map_sums` number `v`; after the last, the weight. -/
def S298 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp v st, H298 k cF m i j d0 sp bp v st →
    Eventually stepX (fun st' => H298 k cF m i j d0 sp bp (v + 1) st' ∨ (v = 23 ∧ H327 k cF m i j d0 sp bp 0 st')) st

/-- Sums chunk `g`; after the last, the next task or the fold's end. -/
def S327 (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ i j d0 sp bp g st, H327 k cF m i j d0 sp bp g st →
    Eventually stepX (fun st' => H327 k cF m i j d0 sp bp (g + 1) st' ∨ (g = 191 ∧
      ((∃ bc' bp', T67 k cF m i (j + 1) d0 sp bc' bp' st') ∨ ∃ bc' bp', A385 k cF m i d0 sp bc' bp' st'))) st

/-- The steps. -/
structure Steps (k : Nat) (BP : MachineData → Prop) : Prop where
  s67 : S67 k BP
  s87 : S87 k BP
  s93 : S93 k BP
  s127 : S127 k BP
  s145 : S145 k BP
  s152 : S152 k BP
  s168 : S168 k BP
  s186 : S186 k BP
  s218 : S218 k BP
  s298 : S298 k BP
  s327 : S327 k BP

/-! ## The loops -/

section
variable {k : Nat} {BP : MachineData → Prop} (hs : Steps k BP) {m : MachineData} (hpre : Pre m) (hbp : BP m)
  {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
include hs hpre hbp

/-- What follows run `x`'s packs. -/
def AfterRun (k : Nat) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z x : Nat)
    (st : MachineState) : Prop :=
  H186 k cF m i j d0 sp bp r z (x + 1) st ∨ (x = 4 ∧ (H152 k cF m i j d0 sp bp r (z + 1) st ∨
    (z = 7 ∧ (H145 k cF m i j d0 sp bp (r + 1) st ∨ (r = 4 ∧ H298 k cF m i j d0 sp bp 0 st)))))

/-- What follows step `z`'s runs. -/
def AfterStep (k : Nat) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z : Nat)
    (st : MachineState) : Prop :=
  H152 k cF m i j d0 sp bp r (z + 1) st ∨
    (z = 7 ∧ (H145 k cF m i j d0 sp bp (r + 1) st ∨ (r = 4 ∧ H298 k cF m i j d0 sp bp 0 st)))

/-- What follows row `r`'s steps. -/
def AfterRow (k : Nat) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r : Nat)
    (st : MachineState) : Prop :=
  H145 k cF m i j d0 sp bp (r + 1) st ∨ (r = 4 ∧ H298 k cF m i j d0 sp bp 0 st)

/-- **The packs** of run `x`. -/
theorem qloop {r z x : Nat} (st : MachineState) (h : H218 k cF m i j d0 sp bp r z x 0 st) :
    Eventually stepX (AfterRun k m i j d0 sp bp r z x) st :=
  Sym.loop (Q := AfterRun k m i j d0 sp bp r z x) (fun n st => ∃ q, H218 k cF m i j d0 sp bp r z x q st ∧ n = 32 - q)
    (fun _ st ⟨q, hq, hn⟩ => Eventually.mono (hs.s218 m hpre hbp i j d0 sp bp r z x q st hq) fun _ h' => h'.elim
      (fun h1 => .inr ⟨32 - (q + 1), by have := hq.lq; have := h1.lq; omega, q + 1, h1, rfl⟩) fun h1 => .inl h1.2)
    ⟨0, h, rfl⟩

/-- **The runs** of step `z`. -/
theorem xloop {r z : Nat} (st : MachineState) (h : H186 k cF m i j d0 sp bp r z 0 st) :
    Eventually stepX (AfterStep k m i j d0 sp bp r z) st :=
  Sym.loop (Q := AfterStep k m i j d0 sp bp r z) (fun n st => ∃ x, H186 k cF m i j d0 sp bp r z x st ∧ n = 5 - x)
    (fun _ st ⟨x, hx, hn⟩ => Eventually.bind (hs.s186 m hpre hbp i j d0 sp bp r z x st hx) fun st1 h1 =>
      Eventually.mono (qloop hs hpre hbp st1 h1) fun _ h' => h'.elim
        (fun h2 => .inr ⟨5 - (x + 1), by have := hx.lx; have := h2.lx; omega, x + 1, h2, rfl⟩) fun h2 => .inl h2.2)
    ⟨0, h, rfl⟩

/-- **The `embed_run`s** of step `z`. -/
theorem eloop {r z : Nat} (st : MachineState) (h : H168 k cF m i j d0 sp bp r z 0 st) :
    Eventually stepX (H186 k cF m i j d0 sp bp r z 0) st :=
  Sym.loop (Q := H186 k cF m i j d0 sp bp r z 0) (fun n st => ∃ e, H168 k cF m i j d0 sp bp r z e st ∧ n = 5 - e)
    (fun _ st ⟨e, he, hn⟩ => Eventually.mono (hs.s168 m hpre hbp i j d0 sp bp r z e st he) fun _ h' => h'.elim
      (fun h1 => .inr ⟨5 - (e + 1), by have := he.le; have := h1.le; omega, e + 1, h1, rfl⟩) fun h1 => .inl h1.2)
    ⟨0, h, rfl⟩

/-- **The steps** of row `r`. -/
theorem zloop {r : Nat} (st : MachineState) (h : H152 k cF m i j d0 sp bp r 0 st) :
    Eventually stepX (AfterRow k m i j d0 sp bp r) st :=
  Sym.loop (Q := AfterRow k m i j d0 sp bp r) (fun n st => ∃ z, H152 k cF m i j d0 sp bp r z st ∧ n = 8 - z)
    (fun _ st ⟨z, hz, hn⟩ => Eventually.bind (hs.s152 m hpre hbp i j d0 sp bp r z st hz) fun st1 h1 =>
      Eventually.bind (eloop hs hpre hbp st1 h1) fun st2 h2 =>
        Eventually.mono (xloop hs hpre hbp st2 h2) fun _ h' => h'.elim
          (fun h3 => .inr ⟨8 - (z + 1), by have := hz.lz; have := h3.lz; omega, z + 1, h3, rfl⟩) fun h3 => .inl h3.2)
    ⟨0, h, rfl⟩

/-- **The rows**. -/
theorem rloop (st : MachineState) (h : H145 k cF m i j d0 sp bp 0 st) :
    Eventually stepX (H298 k cF m i j d0 sp bp 0) st :=
  Sym.loop (Q := H298 k cF m i j d0 sp bp 0) (fun n st => ∃ r, H145 k cF m i j d0 sp bp r st ∧ n = 5 - r)
    (fun _ st ⟨r, hr, hn⟩ => Eventually.bind (hs.s145 m hpre hbp i j d0 sp bp r st hr) fun st1 h1 =>
      Eventually.mono (zloop hs hpre hbp st1 h1) fun _ h' => h'.elim
        (fun h2 => .inr ⟨5 - (r + 1), by have := hr.lr; have := h2.lr; omega, r + 1, h2, rfl⟩) fun h2 => .inl h2.2)
    ⟨0, h, rfl⟩

/-- **The `map_sums`**. -/
theorem vloop (st : MachineState) (h : H298 k cF m i j d0 sp bp 0 st) :
    Eventually stepX (H327 k cF m i j d0 sp bp 0) st :=
  Sym.loop (Q := H327 k cF m i j d0 sp bp 0) (fun n st => ∃ v, H298 k cF m i j d0 sp bp v st ∧ n = 24 - v)
    (fun _ st ⟨v, hv, hn⟩ => Eventually.mono (hs.s298 m hpre hbp i j d0 sp bp v st hv) fun _ h' => h'.elim
      (fun h1 => .inr ⟨24 - (v + 1), by have := hv.lv; have := h1.lv; omega, v + 1, h1, rfl⟩) fun h1 => .inl h1.2)
    ⟨0, h, rfl⟩

/-- **The sums chunks**. -/
theorem gloop (st : MachineState) (h : H327 k cF m i j d0 sp bp 0 st) :
    Eventually stepX (fun st' => (∃ bc' bp', T67 k cF m i (j + 1) d0 sp bc' bp' st') ∨
      ∃ bc' bp', A385 k cF m i d0 sp bc' bp' st') st :=
  Sym.loop (Q := fun st' => (∃ bc' bp', T67 k cF m i (j + 1) d0 sp bc' bp' st') ∨
      ∃ bc' bp', A385 k cF m i d0 sp bc' bp' st')
    (fun n st => ∃ g, H327 k cF m i j d0 sp bp g st ∧ n = 192 - g)
    (fun _ st ⟨g, hg, hn⟩ => Eventually.mono (hs.s327 m hpre hbp i j d0 sp bp g st hg) fun _ h' => h'.elim
      (fun h1 => .inr ⟨192 - (g + 1), by have := hg.lg; have := h1.lg; omega, g + 1, h1, rfl⟩) fun h1 => .inl h1.2)
    ⟨0, h, rfl⟩

end

/-- **The fold's body** from its steps: task `j`'s contribution is `cF`. -/
theorem body {k : Nat} {BP : MachineData → Prop} (hs : Steps k BP) : BodyOk k cF BP := by
  intro m hpre hbp i j d0 sp bc bp st hT
  exact Eventually.bind (hs.s67 m hpre hbp i j d0 sp bc bp st hT) fun st1 ⟨bp', h1⟩ =>
    Eventually.bind (hs.s87 m hpre hbp i j d0 sp bp' st1 h1) fun st2 h2 =>
      Eventually.bind (hs.s93 m hpre hbp i j d0 sp bp' st2 h2) fun st3 h3 =>
        Eventually.bind (hs.s127 m hpre hbp i j d0 sp bp' st3 h3) fun st4 h4 =>
          Eventually.bind (rloop hs hpre hbp st4 h4) fun st5 h5 =>
            Eventually.bind (vloop hs hpre hbp st5 h5) fun st6 h6 => gloop hs hpre hbp st6 h6

end

end

end X86.Pilot.NC3BodyIface
