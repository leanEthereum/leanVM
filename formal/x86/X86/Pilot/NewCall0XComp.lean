module

public import X86.Pilot.NewCall0XCuts

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's steps and their composition

One Prop per step between `NewCall0XCuts`' cuts (`S42` from the head to the index loop, then `S153` to `S1530`, the
error's `S1180`, `S1184`; `SCh` is `chain_ends`' loop, from 241 to 1334, to be split by its own cuts), each to the
cuts its walk's leaves reach. `xbranch` composes them by one loop over a rank that every step raises (`rk`);
`xmssOk_of` gives `NewCall0Model.XmssOk` for the slots' meaning `RVg` and the precondition `Pg`.
-/

namespace X86.Pilot.NewCall0XComp

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts

@[expose] public section

/-! ## The cuts as one family -/

/-- A cut of the branch and its indices. -/
inductive Pt where
  | p153 (s : Nat) | p158 (s : Nat) | p168 (s : Nat) | p174 (s : Nat)
  | p199 | p204 | p212 | p217 | p241 | p1334 | p1344
  | p1367 (lv : Nat) | p1393 (lv : Nat) | p1438 | p1442
  | p1482 (l : Nat) | p1496 (l k : Nat) | p1504 (l k : Nat) | p1511 (l : Nat) | p1517 (l : Nat) | p1522 (l : Nat)
  | p1524 (l c : Nat) | p1530 (l c : Nat)
  | p1180 | p1184

/-- A cut's rank: every step raises it. -/
def rk : Pt → Nat
  | .p153 s => 4 * s | .p158 s => 4 * s + 1 | .p168 s => 4 * s + 2 | .p174 s => 4 * s + 3
  | .p199 => 20 | .p204 => 21 | .p212 => 22 | .p217 => 23 | .p241 => 24 | .p1334 => 26 | .p1344 => 27
  | .p1367 lv => 30 + 2 * lv | .p1393 lv => 31 + 2 * lv | .p1438 => 70 | .p1442 => 71
  | .p1482 l => 100 + 200 * l | .p1496 l k => 101 + 200 * l + 2 * k | .p1504 l k => 102 + 200 * l + 2 * k
  | .p1511 l => 140 + 200 * l | .p1517 l => 141 + 200 * l | .p1522 l => 142 + 200 * l
  | .p1524 l c => 143 + 200 * l + 2 * c | .p1530 l c => 144 + 200 * l + 2 * c
  | .p1180 => 1000 | .p1184 => 1001

section
variable [AllocModel] [XHostV]

/-- The cut `p`. -/
def XAt (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) : Pt → MachineState → Prop
  | .p153 s => X153 k m i d0 s | .p158 s => X158 k m i d0 s | .p168 s => X168 k m i d0 s
  | .p174 s => X174 k m i d0 s
  | .p199 => X199 k m i d0 | .p204 => X204 k m i d0 | .p212 => X212 k m i d0 | .p217 => X217 k m i d0
  | .p241 => X241 k m i d0 | .p1334 => X1334 k m i d0 | .p1344 => X1344 k m i d0
  | .p1367 lv => X1367 k m i d0 lv | .p1393 lv => X1393 k m i d0 lv | .p1438 => X1438 k m i d0
  | .p1442 => X1442 k m i d0
  | .p1482 l => X1482 k m i d0 l | .p1496 l k' => X1496 k m i d0 l k' | .p1504 l k' => X1504 k m i d0 l k'
  | .p1511 l => X1511 k m i d0 l | .p1517 l => X1517 k m i d0 l | .p1522 l => X1522 k m i d0 l
  | .p1524 l c => X1524 k m i d0 l c | .p1530 l c => X1530 k m i d0 l c
  | .p1180 => X1180 k m i d0 | .p1184 => X1184 k m i d0

/-- The store with a leanXMSS slot's meaning. -/
abbrev JX (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) : MachineState → Prop := AtJ k m RVx BLx i d0

/-! ## The steps -/

/-- To the index loop (42 to 153). -/
def S42 (k : Nat) : Prop :=
  ∀ m, Pre m → PX m → ∀ i st, nC m ≤ i ∧ i < nC m + nX m → AtH k m i st →
    Eventually (stepX) (X153 k m i st.data.dmem 0) st

/-- What the head's memory `d0` keeps of the entry's, task `i` in range. -/
def M0 (m : MachineData) (i : Nat) (d0 : DataMem) : Prop := i < eOf m ∧ SameOutside m.dmem d0 (XT m i)

/-- A step from the cut family `A` to the cuts `B`. -/
def Stp {ι : Type} (A : MachineData → Nat → DataMem → ι → MachineState → Prop)
    (B : MachineData → Nat → DataMem → ι → MachineState → Prop) : Prop :=
  ∀ m, Pre m → PX m → ∀ i d0 j st, M0 m i d0 → A m i d0 j st →
    Eventually (stepX) (B m i d0 j) st

/-- The index vector's growth if full (153 to 158 or 168). -/
def S153 (k : Nat) : Prop :=
  Stp (fun m i d0 s => X153 k m i d0 s) fun m i d0 s st => X158 k m i d0 s st ∨ X168 k m i d0 s st
/-- The index entry, `g_pow` (158 to 168). -/
def S158 (k : Nat) : Prop := Stp (fun m i d0 s => X158 k m i d0 s) fun m i d0 s => X168 k m i d0 s
/-- The windows vector's growth if full, or its push and the loop's end (168 to 174, 153 or 199). -/
def S168 (k : Nat) : Prop :=
  Stp (fun m i d0 s => X168 k m i d0 s) fun m i d0 s st =>
    X153 k m i d0 (s + 1) st ∨ X174 k m i d0 s st ∨ X199 k m i d0 st
/-- The window's push, the loop's end (174 to 153 or 199). -/
def S174 (k : Nat) : Prop :=
  Stp (fun m i d0 s => X174 k m i d0 s) fun m i d0 s st => X153 k m i d0 (s + 1) st ∨ X199 k m i d0 st
/-- Pushing `lx_windows` (199 to 204). -/
def S199 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X199 k m i d0) fun m i d0 _ => X204 k m i d0
/-- The bottom digest (204 to 212). -/
def S204 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X204 k m i d0) fun m i d0 _ => X212 k m i d0
/-- The bottom codeword (212 to 217). -/
def S212 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X212 k m i d0) fun m i d0 _ => X217 k m i d0
/-- Not a codeword: the hints' drop; else the chain values' copy (217 to 1180 or 241). -/
def S217 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X217 k m i d0) fun m i d0 _ st => X1180 k m i d0 st ∨ X241 k m i d0 st
/-- **`chain_ends`** and the ends' copy (241 to 1334). -/
def SCh (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X241 k m i d0) fun m i d0 _ => X1334 k m i d0
/-- The leaf (1334 to 1344). -/
def S1334 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1334 k m i d0) fun m i d0 _ => X1344 k m i d0
/-- To the path (1344 to 1367). -/
def S1344 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1344 k m i d0) fun m i d0 _ => X1367 k m i d0 1
/-- Level `lv`'s node (1367 to 1393). -/
def S1367 (k : Nat) : Prop := Stp (fun m i d0 lv => X1367 k m i d0 lv) fun m i d0 lv => X1393 k m i d0 lv
/-- The next level, or the top digest (1393 to 1367 or 1438). -/
def S1393 (k : Nat) : Prop :=
  Stp (fun m i d0 lv => X1393 k m i d0 lv) fun m i d0 lv st => X1367 k m i d0 (lv + 1) st ∨ X1438 k m i d0 st
/-- The top codeword (1438 to 1442). -/
def S1438 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1438 k m i d0) fun m i d0 _ => X1442 k m i d0
/-- Not a codeword: the hints' drop; else the layers' array (1442 to 1180 or 1482). -/
def S1442 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X1442 k m i d0) fun m i d0 _ st => X1180 k m i d0 st ∨ X1482 k m i d0 0 st
/-- A layer's pushes (1482 to 1496; the array's end, 1628, not reached). -/
def S1482 (k : Nat) : Prop :=
  Stp (fun m i d0 l => X1482 k m i d0 l) fun m i d0 l st => X1496 k m i d0 l 0 st ∨ JX k m i d0 st
/-- A path node's push (1496 to 1504). -/
def S1496 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1496 k m i d0 j.1 j.2) fun m i d0 j => X1504 k m i d0 j.1 j.2
/-- The next node, or the randomizer's push (1504 to 1496 or 1511). -/
def S1504 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1504 k m i d0 j.1 j.2) fun m i d0 j st =>
    X1496 k m i d0 j.1 (j.2 + 1) st ∨ X1511 k m i d0 j.1 st
/-- `digit_hints` (1511 to 1517). -/
def S1511 (k : Nat) : Prop := Stp (fun m i d0 l => X1511 k m i d0 l) fun m i d0 l => X1517 k m i d0 l
/-- Pushing the digits (1517 to 1522). -/
def S1517 (k : Nat) : Prop := Stp (fun m i d0 l => X1517 k m i d0 l) fun m i d0 l => X1522 k m i d0 l
/-- To the chain values (1522 to 1524). -/
def S1522 (k : Nat) : Prop := Stp (fun m i d0 l => X1522 k m i d0 l) fun m i d0 l => X1524 k m i d0 l 0
/-- A chain value's push (1524 to 1530). -/
def S1524 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1524 k m i d0 j.1 j.2) fun m i d0 j => X1530 k m i d0 j.1 j.2
/-- The next value, the next layer, or the result (1530 to 1524, 1482 or 1628). -/
def S1530 (k : Nat) : Prop :=
  Stp (fun m i d0 (j : Nat × Nat) => X1530 k m i d0 j.1 j.2) fun m i d0 j st =>
    X1524 k m i d0 j.1 (j.2 + 1) st ∨ X1482 k m i d0 (j.1 + 1) st ∨ JX k m i d0 st
/-- Freeing the hints' block if any, or the error (1180 to 1184 or 1628). -/
def S1180 (k : Nat) : Prop :=
  Stp (fun m i d0 (_ : Unit) => X1180 k m i d0) fun m i d0 _ st => X1184 k m i d0 st ∨ JX k m i d0 st
/-- The error (1184 to 1628). -/
def S1184 (k : Nat) : Prop := Stp (fun m i d0 (_ : Unit) => X1184 k m i d0) fun m i d0 _ => JX k m i d0

/-- **The steps**. -/
structure Steps (k : Nat) : Prop where
  s42 : S42 k
  s153 : S153 k
  s158 : S158 k
  s168 : S168 k
  s174 : S174 k
  s199 : S199 k
  s204 : S204 k
  s212 : S212 k
  s217 : S217 k
  sch : SCh k
  s1334 : S1334 k
  s1344 : S1344 k
  s1367 : S1367 k
  s1393 : S1393 k
  s1438 : S1438 k
  s1442 : S1442 k
  s1482 : S1482 k
  s1496 : S1496 k
  s1504 : S1504 k
  s1511 : S1511 k
  s1517 : S1517 k
  s1522 : S1522 k
  s1524 : S1524 k
  s1530 : S1530 k
  s1180 : S1180 k
  s1184 : S1184 k

/-! ## The composition -/

/-- What a cut's step reaches: a cut of higher rank, or the store. -/
def Nx (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (p : Pt) (st : MachineState) : Prop :=
  (∃ p', rk p < rk p' ∧ rk p' < 2000 ∧ XAt k m i d0 p' st) ∨ JX k m i d0 st

theorem nx {k : Nat} {m : MachineData} {i : Nat} {d0 : DataMem} {p : Pt} (p' : Pt) {st : MachineState}
    (h : XAt k m i d0 p' st) (hr : rk p < rk p') (hb : rk p' < 2000) : Nx k m i d0 p st :=
  .inl ⟨p', hr, hb, h⟩

/-- **Each step raises the rank**. -/
theorem gen {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m) (hx : PX m) {i : Nat} {d0 : DataMem}
    (h0 : M0 m i d0) :
    ∀ (p : Pt) (st : MachineState), XAt k m i d0 p st → Eventually (stepX) (Nx k m i d0 p) st
  | .p153 s, st, h => Eventually.mono (hs.s153 m hpre hx i d0 s st h0 h) fun _ h' => by
      have := h.lt
      exact h'.elim (fun h' => nx (.p158 s) h' (by simp only [rk]; omega) (by simp only [rk]; omega))
        (fun h' => nx (.p168 s) h' (by simp only [rk]; omega) (by simp only [rk]; omega))
  | .p158 s, st, h => Eventually.mono (hs.s158 m hpre hx i d0 s st h0 h) fun _ h' => by
      have := h.lt
      exact nx (.p168 s) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p168 s, st, h => Eventually.mono (hs.s168 m hpre hx i d0 s st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h' | h'
      · exact nx (.p153 (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p174 s) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx .p199 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p174 s, st, h => Eventually.mono (hs.s174 m hpre hx i d0 s st h0 h) fun _ h' => by
      have := h.lt
      rcases h' with h' | h'
      · exact nx (.p153 (s + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx .p199 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p199, st, h => Eventually.mono (hs.s199 m hpre hx i d0 () st h0 h) fun _ h' =>
      nx .p204 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p204, st, h => Eventually.mono (hs.s204 m hpre hx i d0 () st h0 h) fun _ h' =>
      nx .p212 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p212, st, h => Eventually.mono (hs.s212 m hpre hx i d0 () st h0 h) fun _ h' =>
      nx .p217 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p217, st, h => Eventually.mono (hs.s217 m hpre hx i d0 () st h0 h) fun _ h' =>
      h'.elim (fun h' => nx .p1180 h' (by simp only [rk]; omega) (by simp only [rk]; omega))
        (fun h' => nx .p241 h' (by simp only [rk]; omega) (by simp only [rk]; omega))
  | .p241, st, h => Eventually.mono (hs.sch m hpre hx i d0 () st h0 h) fun _ h' =>
      nx .p1334 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1334, st, h => Eventually.mono (hs.s1334 m hpre hx i d0 () st h0 h) fun _ h' =>
      nx .p1344 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1344, st, h => Eventually.mono (hs.s1344 m hpre hx i d0 () st h0 h) fun _ h' =>
      nx (.p1367 1) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1367 lv, st, h => Eventually.mono (hs.s1367 m hpre hx i d0 lv st h0 h) fun _ h' => by
      have := h.hi
      exact nx (.p1393 lv) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1393 lv, st, h => Eventually.mono (hs.s1393 m hpre hx i d0 lv st h0 h) fun _ h' => by
      have := h.hi
      exact h'.elim (fun h' => nx (.p1367 (lv + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega))
        (fun h' => nx .p1438 h' (by simp only [rk]; omega) (by simp only [rk]; omega))
  | .p1438, st, h => Eventually.mono (hs.s1438 m hpre hx i d0 () st h0 h) fun _ h' =>
      nx .p1442 h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1442, st, h => Eventually.mono (hs.s1442 m hpre hx i d0 () st h0 h) fun _ h' =>
      h'.elim (fun h' => nx .p1180 h' (by simp only [rk]; omega) (by simp only [rk]; omega))
        (fun h' => nx (.p1482 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega))
  | .p1482 l, st, h => Eventually.mono (hs.s1482 m hpre hx i d0 l st h0 h) fun _ h' => by
      have := h.lt
      exact h'.elim (fun h' => nx (.p1496 l 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)) .inr
  | .p1496 l k', st, h => Eventually.mono (hs.s1496 m hpre hx i d0 (l, k') st h0 h) fun _ h' => by
      have := h.lt
      have := h.xl.lt
      exact nx (.p1504 l k') h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1504 l k', st, h => Eventually.mono (hs.s1504 m hpre hx i d0 (l, k') st h0 h) fun _ h' => by
      have := h.lt
      have := h.xl.lt
      exact h'.elim (fun h' => nx (.p1496 l (k' + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega))
        (fun h' => nx (.p1511 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega))
  | .p1511 l, st, h => Eventually.mono (hs.s1511 m hpre hx i d0 l st h0 h) fun _ h' => by
      have := h.xl.lt
      exact nx (.p1517 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1517 l, st, h => Eventually.mono (hs.s1517 m hpre hx i d0 l st h0 h) fun _ h' => by
      have := h.xl.lt
      exact nx (.p1522 l) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1522 l, st, h => Eventually.mono (hs.s1522 m hpre hx i d0 l st h0 h) fun _ h' => by
      have := h.xl.lt
      exact nx (.p1524 l 0) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1524 l c, st, h => Eventually.mono (hs.s1524 m hpre hx i d0 (l, c) st h0 h) fun _ h' => by
      have := h.lt
      have := h.xl.lt
      exact nx (.p1530 l c) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
  | .p1530 l c, st, h => Eventually.mono (hs.s1530 m hpre hx i d0 (l, c) st h0 h) fun _ h' => by
      have := h.lt
      have := h.xl.lt
      rcases h' with h' | h' | h'
      · exact nx (.p1524 l (c + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact nx (.p1482 (l + 1)) h' (by simp only [rk]; omega) (by simp only [rk]; omega)
      · exact .inr h'
  | .p1180, st, h => Eventually.mono (hs.s1180 m hpre hx i d0 () st h0 h) fun _ h' =>
      h'.elim (fun h' => nx .p1184 h' (by simp only [rk]; omega) (by simp only [rk]; omega)) .inr
  | .p1184, st, h => Eventually.mono (hs.s1184 m hpre hx i d0 () st h0 h) fun _ h' => .inr h'

/-- **The branch**: from the head, a leanXMSS slot's result at the store. -/
theorem xbranch {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m) (hx : PX m) {i : Nat}
    (hi : nC m ≤ i ∧ i < nC m + nX m) {st : MachineState} (hH : AtH k m i st) :
    Eventually (stepX) (JX k m i st.data.dmem) st := by
  refine Eventually.bind (hs.s42 m hpre hx i st hi hH) fun st1 h1 => ?_
  have hl : ∀ {n : Nat} {s : MachineState},
      (∃ p, n = 2000 - rk p ∧ rk p < 2000 ∧ XAt k m i st.data.dmem p s) →
      Eventually (stepX) (JX k m i st.data.dmem) s :=
    Sym.loop (fun n s => ∃ p, n = 2000 - rk p ∧ rk p < 2000 ∧ XAt k m i st.data.dmem p s)
      (fun _ s ⟨p, hn, hb, hp⟩ => Eventually.mono (gen hs hpre hx ⟨hH.hi, hH.frame⟩ p s hp) fun _ h' =>
        h'.elim (fun ⟨p', hr, hb', hp'⟩ => .inr ⟨_, by omega, p', rfl, hb', hp'⟩) .inl)
  exact hl ⟨.p153 0, rfl, by simp only [rk]; omega, h1⟩

/-- The store with `RVx` is the store with `RVg`, in a leanXMSS slot. -/
theorem atJ_g {k : Nat} {RVc RVs : SlotV} {BLc BLs : SlotB} {m : MachineData} {i : Nat} {d0 : DataMem}
    {st : MachineState} (hi : nC m ≤ i ∧ i < nC m + nX m) (h : JX k m i d0 st) :
    AtJ k m (RVg RVc RVs) (BLg BLc BLs) i d0 st := by
  obtain ⟨pc, r12, r13, rbp, rsp, cf, cst, c1176, fr, kp, lv, val, blk⟩ := h
  exact ⟨pc, r12, r13, rbp, rsp, cf, cst, c1176, fr, kp, lv, by rw [rvg_x hi]; exact val,
    by rw [blg_x hi]; exact blk⟩

/-- **`XmssOk` from the steps**, for the slots' meaning `RVg` and the precondition `Pg`. -/
theorem xmssOk_of {k : Nat} (hs : Steps k) {Pc Ps : MachineData → Prop} {RVc RVs : SlotV} {BLc BLs : SlotB} :
    XmssOk k (Pg Pc Ps) (RVg RVc RVs) (BLg BLc BLs) := fun _ hpre hP _ _ hi hH =>
  Eventually.mono (xbranch hs hpre hP.2.1 hi hH) fun _ h => atJ_g hi h

end

end

end X86.Pilot.NewCall0XComp
