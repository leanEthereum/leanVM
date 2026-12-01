module

public import X86.Pilot.NewCall0XChCuts2
public import X86.Pilot.NewCall0XComp

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop (241 to 1334), the steps and their composition

One Prop per walk between `NewCall0XChCuts`' cuts, each to the cuts its leaves reach (a call's leaf to the cut after
it); `chLoop` composes them by one loop over a rank every step raises (`rq`, round `f` weighing 1000), and
`sch_of` gives `NewCall0XComp.SCh`: from 241 (`T241`) to round 0's head, the rounds, and from round 2's end the ends'
copy to 2240 (`T401`, to 1334).
-/

namespace X86.Pilot.NewCall0XChComp

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts X86.Pilot.NewCall0XComp

@[expose] public section

/-- A cut of the loop: round `f`, a chain `j`, an input or digest `k`, a hash `o`. -/
inductive Q where
  | q242 (f : Nat) | q247 (f j : Nat) | q292 (f : Nat) | q256 (f j : Nat) | q268 (f j : Nat) | q283 (f j : Nat)
  | q342 (f : Nat) | q355 (f : Nat) | q425 (f k : Nat) | q442 (f k : Nat) | q453 (f k : Nat) | q457 (f k : Nat)
  | q474 (f : Nat) | q478 (f o : Nat) | q317 (f : Nat) | q317e (f : Nat) | q321 (f : Nat) | q329 (f : Nat)
  | q334 (f k : Nat) | q367 (f : Nat) | q374 (f k : Nat) | q388 (f : Nat) | q393 (f : Nat) | q401 (f : Nat)

/-- A cut's rank in its round. -/
def rq0 : Q → Nat
  | .q242 _ => 0 | .q247 _ j => 1 + j | .q256 _ _ => 60 | .q268 _ j => 61 + 2 * j | .q283 _ j => 62 + 2 * j
  | .q342 _ => 180 | .q355 _ => 181 | .q425 _ k => 200 + 4 * k | .q442 _ k => 201 + 4 * k
  | .q453 _ k => 202 + 4 * k | .q457 _ k => 203 + 4 * k | .q474 _ => 440 | .q478 _ o => 441 + o
  | .q292 _ => 500 | .q317 _ => 510 | .q317e _ => 510 | .q321 _ => 511 | .q329 _ => 512 | .q334 _ k => 513 + k
  | .q367 _ => 580 | .q374 _ k => 581 + k | .q388 _ => 640 | .q393 _ => 641 | .q401 _ => 650

/-- A cut's round. -/
def rf : Q → Nat
  | .q242 f | .q247 f _ | .q292 f | .q256 f _ | .q268 f _ | .q283 f _ | .q342 f | .q355 f | .q425 f _ | .q442 f _
  | .q453 f _ | .q457 f _ | .q474 f | .q478 f _ | .q317 f | .q317e f | .q321 f | .q329 f | .q334 f _ | .q367 f
  | .q374 f _ | .q388 f | .q393 f | .q401 f => f

/-- **A cut's rank**: every step raises it. -/
def rq (q : Q) : Nat := 1000 * rf q + rq0 q

section
variable [AllocModel] [XHostV]

/-- The cut `q`. -/
def YAt (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) : Q → MachineState → Prop
  | .q242 f => Y242 k m i d0 f | .q247 f j => Y247 k m i d0 f j | .q292 f => Y292 k m i d0 f
  | .q256 f j => Y256 k m i d0 f j | .q268 f j => Y268 k m i d0 f j | .q283 f j => Y283 k m i d0 f j
  | .q342 f => Y342 k m i d0 f | .q355 f => Y355 k m i d0 f | .q425 f k' => Y425 k m i d0 f k'
  | .q442 f k' => Y442 k m i d0 f k' | .q453 f k' => Y453 k m i d0 f k' | .q457 f k' => Y457 k m i d0 f k'
  | .q474 f => Y474 k m i d0 f | .q478 f o => Y478 k m i d0 f o | .q317 f => Y317 k m i d0 f
  | .q317e f => Y317e k m i d0 f | .q321 f => Y321 k m i d0 f | .q329 f => Y329 k m i d0 f
  | .q334 f k' => Y334 k m i d0 f k' | .q367 f => Y367 k m i d0 f | .q374 f k' => Y374 k m i d0 f k'
  | .q388 f => Y388 k m i d0 f | .q393 f => Y393 k m i d0 f | .q401 f => Y401 k m i d0 f

/-! ## The steps -/

/-- To round 0's head (241 to 242). -/
def T241 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X241 k m i d0) fun m i d0 _ => Y242 k m i d0 0
/-- The digit scan's start (242 to 247). -/
def T242 (k : Nat) : Prop := Stp (fun m i d0 f => Y242 k m i d0 f) fun m i d0 f => Y247 k m i d0 f 0
/-- A digit: the next, none running, or `malloc` at the first running (247 to 247, 292 or 256). -/
def T247 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y247 k m i d0 p.1 p.2) fun m i d0 p st =>
    Y247 k m i d0 p.1 (p.2 + 1) st ∨ Y292 k m i d0 p.1 st ∨ Y256 k m i d0 p.1 p.2 st
/-- The vector of the first running chain (256 to 268). -/
def T256 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y256 k m i d0 p.1 p.2) fun m i d0 p => Y268 k m i d0 p.1 (p.2 + 1)
/-- A chain: the next, its push, `grow_amortized`, or the collection's end (268 to 268, 283 or 342). -/
def T268 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y268 k m i d0 p.1 p.2) fun m i d0 p st =>
    Y268 k m i d0 p.1 (p.2 + 1) st ∨ Y283 k m i d0 p.1 p.2 st ∨ Y342 k m i d0 p.1 st
/-- The push after the growth (283 to 268). -/
def T283 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y283 k m i d0 p.1 p.2) fun m i d0 p => Y268 k m i d0 p.1 (p.2 + 1)
/-- `__rust_alloc(64 n)` (342 to 355). -/
def T342 (k : Nat) : Prop := Stp (fun m i d0 f => Y342 k m i d0 f) fun m i d0 f => Y355 k m i d0 f
/-- The inputs' vector (355 to 425). -/
def T355 (k : Nat) : Prop := Stp (fun m i d0 f => Y355 k m i d0 f) fun m i d0 f => Y425 k m i d0 f 0
/-- The payload, appending the public parameter (425 to 442). -/
def T425 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y425 k m i d0 p.1 p.2) fun m i d0 p => Y442 k m i d0 p.1 p.2
/-- The address, appending it (442 to 453). -/
def T442 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y442 k m i d0 p.1 p.2) fun m i d0 p => Y453 k m i d0 p.1 p.2
/-- Appending the payload (453 to 457). -/
def T453 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y453 k m i d0 p.1 p.2) fun m i d0 p => Y457 k m i d0 p.1 p.2
/-- The next input, or `__rust_alloc(32 n)` (457 to 425 or 474). -/
def T457 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y457 k m i d0 p.1 p.2) fun m i d0 p st =>
    Y425 k m i d0 p.1 (p.2 + 1) st ∨ Y474 k m i d0 p.1 st
/-- The zero fill's start (474 to 478). -/
def T474 (k : Nat) : Prop := Stp (fun m i d0 f => Y474 k m i d0 f) fun m i d0 f => Y478 k m i d0 f 0
/-- A hash's zeros, or `hash_many` (478 to 478 or 317). -/
def T478 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y478 k m i d0 p.1 p.2) fun m i d0 p st =>
    Y478 k m i d0 p.1 (p.2 + 1) st ∨ Y317 k m i d0 p.1 st
/-- `hash_many` of none (292 to 317). -/
def T292 (k : Nat) : Prop := Stp (fun m i d0 f => Y292 k m i d0 f) fun m i d0 f => Y317e k m i d0 f
/-- To the round's end, none running (317 to 401). -/
def T317e (k : Nat) : Prop := Stp (fun m i d0 f => Y317e k m i d0 f) fun m i d0 f => Y401 k m i d0 f
/-- Freeing the inputs (317 to 321). -/
def T317 (k : Nat) : Prop := Stp (fun m i d0 f => Y317 k m i d0 f) fun m i d0 f => Y321 k m i d0 f
/-- `__rust_alloc(16 n)` (321 to 329). -/
def T321 (k : Nat) : Prop := Stp (fun m i d0 f => Y321 k m i d0 f) fun m i d0 f => Y329 k m i d0 f
/-- The copy's start (329 to 334). -/
def T329 (k : Nat) : Prop := Stp (fun m i d0 f => Y329 k m i d0 f) fun m i d0 f => Y334 k m i d0 f 0
/-- A digest's copy, or freeing the hashes (334 to 334 or 367). -/
def T334 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y334 k m i d0 p.1 p.2) fun m i d0 p st =>
    Y334 k m i d0 p.1 (p.2 + 1) st ∨ Y367 k m i d0 p.1 st
/-- The scatter's start (367 to 374). -/
def T367 (k : Nat) : Prop := Stp (fun m i d0 f => Y367 k m i d0 f) fun m i d0 f => Y374 k m i d0 f 0
/-- A digest scattered: the next, or the end (374 to 374 or 388). -/
def T374 (k : Nat) : Prop :=
  Stp (fun m i d0 (p : Nat × Nat) => Y374 k m i d0 p.1 p.2) fun m i d0 p st =>
    Y374 k m i d0 p.1 (p.2 + 1) st ∨ Y388 k m i d0 p.1 st
/-- Freeing the digests (388 to 393). -/
def T388 (k : Nat) : Prop := Stp (fun m i d0 f => Y388 k m i d0 f) fun m i d0 f => Y393 k m i d0 f
/-- Freeing the running chains (393 to 401). -/
def T393 (k : Nat) : Prop := Stp (fun m i d0 f => Y393 k m i d0 f) fun m i d0 f => Y401 k m i d0 f
/-- The next round, or the ends' copy (401 to 242 or 1334). -/
def T401 (k : Nat) : Prop :=
  Stp (fun m i d0 f => Y401 k m i d0 f) fun m i d0 f st => Y242 k m i d0 (f + 1) st ∨ X1334 k m i d0 st

/-- **The steps**. -/
structure ChSteps (k : Nat) : Prop where
  t241 : T241 k
  t242 : T242 k
  t247 : T247 k
  t256 : T256 k
  t268 : T268 k
  t283 : T283 k
  t342 : T342 k
  t355 : T355 k
  t425 : T425 k
  t442 : T442 k
  t453 : T453 k
  t457 : T457 k
  t474 : T474 k
  t478 : T478 k
  t292 : T292 k
  t317e : T317e k
  t317 : T317 k
  t321 : T321 k
  t329 : T329 k
  t334 : T334 k
  t367 : T367 k
  t374 : T374 k
  t388 : T388 k
  t393 : T393 k
  t401 : T401 k

/-! ## The composition -/

/-- What a cut's step reaches: a cut of higher rank, or the ends' copy. -/
def Nq (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (q : Q) (st : MachineState) : Prop :=
  (∃ q', rq q < rq q' ∧ rq q' < 3000 ∧ YAt k m i d0 q' st) ∨ X1334 k m i d0 st

theorem nq {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {q : Q} (q' : Q) {st : MachineState}
    (h : YAt k m i d0 q' st) (hr : rq q < rq q') (hb : rq q' < 3000) : Nq k m i d0 q st :=
  .inl ⟨q', hr, hb, h⟩

/-- **Each step raises the rank**. -/
theorem genQ {k : Nat} (hs : ChSteps k) {m : MachineData} (hpre : Pre m) (hx : PX m) {i : Nat} {d0 : DataMem}
    (h0 : M0 m i d0) :
    ∀ (q : Q) (st : MachineState), YAt k m i d0 q st → Eventually (stepX) (Nq k m i d0 q) st
  | .q242 f, st, h => Eventually.mono (hs.t242 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yb.lt
      exact nq (.q247 f 0) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q247 f j, st, h => Eventually.mono (hs.t247 m hpre hx i d0 (f, j) st h0 h) fun _ h' => by
      have := h.yb.lt
      have := h.le
      rcases h' with h' | h' | h'
      · have := h'.le
        exact nq (.q247 f (j + 1)) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
      · exact nq (.q292 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
      · have := h'.lt
        exact nq (.q256 f j) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q256 f j, st, h => Eventually.mono (hs.t256 m hpre hx i d0 (f, j) st h0 h) fun _ h' => by
      have := h.yb.lt
      have := h.lt
      exact nq (.q268 f (j + 1)) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q268 f j, st, h => Eventually.mono (hs.t268 m hpre hx i d0 (f, j) st h0 h) fun _ h' => by
      have := h.yb.lt
      have := h.le
      rcases h' with h' | h' | h'
      · have := h'.le
        exact nq (.q268 f (j + 1)) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
      · exact nq (.q283 f j) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
      · exact nq (.q342 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q283 f j, st, h => Eventually.mono (hs.t283 m hpre hx i d0 (f, j) st h0 h) fun _ h' => by
      have := h.yb.lt
      have := h.lt
      exact nq (.q268 f (j + 1)) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q342 f, st, h => Eventually.mono (hs.t342 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yb.lt
      exact nq (.q355 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q355 f, st, h => Eventually.mono (hs.t355 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yb.lt
      exact nq (.q425 f 0) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q425 f k', st, h => Eventually.mono (hs.t425 m hpre hx i d0 (f, k') st h0 h) fun _ h' => by
      have := h.yr.yb.lt
      have := h.lt
      have := nR_le m i f
      exact nq (.q442 f k') h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q442 f k', st, h => Eventually.mono (hs.t442 m hpre hx i d0 (f, k') st h0 h) fun _ h' => by
      have := h.yr.yb.lt
      have := h.lt
      have := nR_le m i f
      exact nq (.q453 f k') h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q453 f k', st, h => Eventually.mono (hs.t453 m hpre hx i d0 (f, k') st h0 h) fun _ h' => by
      have := h.yr.yb.lt
      have := h.lt
      have := nR_le m i f
      exact nq (.q457 f k') h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q457 f k', st, h => Eventually.mono (hs.t457 m hpre hx i d0 (f, k') st h0 h) fun _ h' => by
      have := h.yr.yb.lt
      have := h.lt
      have := nR_le m i f
      rcases h' with h' | h'
      · have := h'.lt
        exact nq (.q425 f (k' + 1)) h' (by simp only [rq, rq0, rf]; omega)
          (by simp only [rq, rq0, rf]; omega)
      · exact nq (.q474 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q474 f, st, h => Eventually.mono (hs.t474 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yd.yr.yb.lt
      exact nq (.q478 f 0) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q478 f o, st, h => Eventually.mono (hs.t478 m hpre hx i d0 (f, o) st h0 h) fun _ h' => by
      have := h.yd.yr.yb.lt
      have := h.lt
      have := nR_le m i f
      rcases h' with h' | h'
      · have := h'.lt
        exact nq (.q478 f (o + 1)) h' (by simp only [rq, rq0, rf]; omega)
          (by simp only [rq, rq0, rf]; omega)
      · exact nq (.q317 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q292 f, st, h => Eventually.mono (hs.t292 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yb.lt
      exact nq (.q317e f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q317e f, st, h => Eventually.mono (hs.t317e m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yb.lt
      exact nq (.q401 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q317 f, st, h => Eventually.mono (hs.t317 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yd.yr.yb.lt
      exact nq (.q321 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q321 f, st, h => Eventually.mono (hs.t321 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yh.yr.yb.lt
      exact nq (.q329 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q329 f, st, h => Eventually.mono (hs.t329 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yh.yr.yb.lt
      exact nq (.q334 f 0) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q334 f k', st, h => Eventually.mono (hs.t334 m hpre hx i d0 (f, k') st h0 h) fun _ h' => by
      have := h.yh.yr.yb.lt
      have := h.lt
      have := nR_le m i f
      rcases h' with h' | h'
      · have := h'.lt
        exact nq (.q334 f (k' + 1)) h' (by simp only [rq, rq0, rf]; omega)
          (by simp only [rq, rq0, rf]; omega)
      · exact nq (.q367 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q367 f, st, h => Eventually.mono (hs.t367 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yg.yr.yb.lt
      exact nq (.q374 f 0) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q374 f k', st, h => Eventually.mono (hs.t374 m hpre hx i d0 (f, k') st h0 h) fun _ h' => by
      have := h.yg.yr.yb.lt
      have := h.lt
      have := nR_le m i f
      rcases h' with h' | h'
      · have := h'.lt
        exact nq (.q374 f (k' + 1)) h' (by simp only [rq, rq0, rf]; omega)
          (by simp only [rq, rq0, rf]; omega)
      · exact nq (.q388 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q388 f, st, h => Eventually.mono (hs.t388 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yb.lt
      exact nq (.q393 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q393 f, st, h => Eventually.mono (hs.t393 m hpre hx i d0 f st h0 h) fun _ h' => by
      have := h.yb.lt
      exact nq (.q401 f) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
  | .q401 f, st, h => Eventually.mono (hs.t401 m hpre hx i d0 f st h0 h) fun _ h' => by
      rcases h' with h' | h'
      · have := h'.yb.lt
        exact nq (.q242 (f + 1)) h' (by simp only [rq, rq0, rf]; omega) (by simp only [rq, rq0, rf]; omega)
      · exact .inr h'

/-- **The rounds**: from any cut, the ends' copy. -/
theorem chLoop {k : Nat} (hs : ChSteps k) {m : MachineData} (hpre : Pre m) (hx : PX m) {i : Nat} {d0 : DataMem}
    (h0 : M0 m i d0) {q : Q} {st : MachineState} (hq : YAt k m i d0 q st) (hb : rq q < 3000) :
    Eventually (stepX) (X1334 k m i d0) st :=
  Sym.loop (fun n s => ∃ q, n = 3000 - rq q ∧ rq q < 3000 ∧ YAt k m i d0 q s)
    (fun _ s ⟨q, hn, hb, hq⟩ => Eventually.mono (genQ hs hpre hx h0 q s hq) fun _ h' =>
      h'.elim (fun ⟨q', hr, hb', hq'⟩ => .inr ⟨_, by omega, q', rfl, hb', hq'⟩) .inl)
    ⟨q, rfl, hb, hq⟩

/-- **`chain_ends` and the ends' copy** (`SCh`) from the steps. -/
theorem sch_of {k : Nat} (hs : ChSteps k) : SCh k := fun m hpre hx i d0 _ st h0 h =>
  Eventually.bind (hs.t241 m hpre hx i d0 () st h0 h) fun _ h1 =>
    chLoop hs hpre hx h0 (q := .q242 0) h1 (by simp only [rq, rq0, rf]; omega)

end

end

end X86.Pilot.NewCall0XChComp
