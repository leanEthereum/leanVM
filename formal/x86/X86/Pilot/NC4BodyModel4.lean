module

public import X86.Pilot.NC4BodyModel3

/-!
# `skip::sums`' fold body (`New_call_4`): the mixed points (stage 4)

`MIXED_POINTS` (`mixedPoints`, the slot `p` and the place `pl` of its highest digit at infinity, in the Rust's order)
and the slots' values (`sv`): a slot without a digit at infinity holds its pack (`binIdx`, the inverse of `ternary`),
a mixed one the XOR of the slots `p - 2 pl` and `p - pl`. The mixed points' loop (head 254, turn `t` at
`mixedPoints[t]`) fills each copy's slot `p`, then XORs into block row `t` the products
`clmul8_low(extended[a][p], extended[b][p])` times each run's weights (`Wide8::mul`), `[a, b] = CHI_RUNS[x]`
(`contribRow`). A row's 32 words as the binary keeps them: half `h` (the weights' run), then four 128-bit pairs, lane
`i` at group `g` and pair `e` (`laneOf`), its two words.
-/

namespace X86.Pilot.NC4BodyModel4

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3

@[expose] public section

/-- `MIXED_POINTS`: for each place `1, 3, 9, 27`, the slots whose highest digit at infinity is there. -/
def mixedPoints : List (Nat × Nat) :=
  [1, 3, 9, 27].flatMap fun place => (List.range 162).filterMap fun p =>
    if p % 81 / place % 3 = 2 ∧ ([3, 9, 27].all fun h => !(decide (place < h) && p % 81 / h % 3 == 2)) then
      some (p, place)
    else none

def mpP (t : Nat) : Nat := (mixedPoints.getD t (0, 0)).1
def mpL (t : Nat) : Nat := (mixedPoints.getD t (0, 0)).2

/-- The place of a slot's highest digit at infinity, or 0. -/
def hpl (s : Nat) : Nat :=
  if s % 81 / 27 % 3 = 2 then 27 else if s % 81 / 9 % 3 = 2 then 9 else if s % 81 / 3 % 3 = 2 then 3
  else if s % 81 % 3 = 2 then 1 else 0

/-- The pack at a binary slot: `ternary`'s inverse. -/
def binIdx (s : Nat) : Nat :=
  s % 81 % 3 + 2 * (s % 81 / 3 % 3) + 4 * (s % 81 / 9 % 3) + 8 * (s % 81 / 27 % 3) + 16 * (s / 81)

theorem hpl_pos {s : Nat} (h : hpl s ≠ 0) : 0 < s := Nat.pos_of_ne_zero fun h0 => h (by subst h0; rfl)

/-- Slot `s` lane `i` of the copy of position `pos`. -/
def sv (m : MachineData) (j pos s i : Nat) : BitVec 64 :=
  if _h : hpl s = 0 then emb m j pos (binIdx s) i
  else sv m j pos (s - 2 * hpl s) i ^^^ sv m j pos (s - hpl s) i
termination_by s
decreasing_by
  all_goals have := hpl_pos _h; have : 0 < hpl s := Nat.pos_of_ne_zero _h; omega

/-- Lane `i` of row word `w`'s 128-bit pair, its weights' run `h = w / 16` and word `w % 2`. -/
def laneOf (w : Nat) : Nat := 4 * (w % 16 / 4 / 2) + w % 16 / 4 % 2 + 2 * (w % 4 / 2)

/-- `clmul8_low`'s lane: the low word of a carry-less product. -/
def lo64 (a b : BitVec 64) : BitVec 64 := (BitVec.clmul a b).extractLsb' 0 64

/-- Row `t`'s word `w` from step `z` of row `r`: over the five runs `x`, the product of the slot `p` lanes of
copies `x + 1` and `x + 2` with run `x`'s weight, word `w % 2` of the 128-bit product. -/
def contribRow (m : MachineData) (j r z t w : Nat) : BitVec 64 :=
  xs 5 fun x => (BitVec.clmul (lo64 (sv m j (jsN r z ((x + 1) % 5)) (mpP t) (laneOf w))
    (sv m j (jsN r z ((x + 2) % 5)) (mpP t) (laneOf w)))
    (wdW m (jsN r z x + 1600 * (w / 16) + laneOf w))).extractLsb' (64 * (w % 2)) 64

/-- The rows during step `z` of row `r`'s loop, before turn `t`. -/
def rowMix (m : MachineData) (j r z : Nat) (ra : Nat → Nat → BitVec 64) (t : Nat) : Nat → Nat → BitVec 64 :=
  fun t' w => if t' < t then ra t' w ^^^ contribRow m j r z t' w else ra t' w

/-- Slots filled before turn `t`: the binary ones and the mixed points before it. -/
def Done (t s : Nat) : Prop := hpl s = 0 ∨ ∃ t' < t, mpP t' = s

/-- The slots filled, at their values. -/
def SlotD (m : MachineData) (d : DataMem) (j r z t : Nat) : Prop :=
  ∀ q < 5, ∀ s < 162, Done t s → ∀ i < 8, fw m d (6752 + 10368 * q + 64 * s + 8 * i) = sv m j (jsN r z q) s i

section
variable [XHostV]

/-- Turn `t`'s head (254). -/
structure H254 (k : Nat) (c : Cf) (m : MachineData) (i j r z : Nat) (ra : Nat → Nat → BitVec 64) (t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 254)
  rz : Rz c m i j r z (rowMix m j r z ra t) st
  lt : t < 130
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 t
  r10 : st.data.regs.get64 .r10 = F m + BitVec.ofNat 64 6784
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (7 - z)
  slots : SlotD m st.data.dmem j r z t
  wt : WtD m st.data.dmem r z

end

end

end X86.Pilot.NC4BodyModel4
