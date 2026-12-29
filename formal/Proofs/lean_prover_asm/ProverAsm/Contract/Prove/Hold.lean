module

public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# A runtime that holds bytes of the caller

The code before the first dispatch must leave some memory as it is: the loaded image's bytes, the statics and the blocks
of a pool that an earlier call set up, and the hole, which stays unmapped. The contracts of that code do not say so: a
contract says that a call changes only the runtime's memory, the stack and some objects, and nothing says that these
bytes are none of those at a later call.

**The idea.** Each of those contracts holds for each `Runtime`. `Runtime.hold H` is the runtime `rt` that also owns the
bytes `H.F`, that does not show the live blocks `H.L`, and whose invariant says that the bytes are as in the memory
`H.d₀`. A runtime's invariant may speak of all bytes that its state owns (`Runtime.inv_frame`), so this is a runtime.
The
code does not write the runtime's memory, so its proof at this runtime carries the bytes through each call. At each
state
with `RtPre` (`HeldAt`), they are as in `H.d₀`, off `rt`'s own memory, off the live blocks that the code sees, off the
stack and off the GOT slots, and the blocks `H.L` are still live.

A byte of `H.F` is data memory or a byte of the hole (`InHole`) that is unmapped. Each contract of the C library says
that the hole is left alone (`HoleKept`).

- `HoldSet`, `RtState.hold`, `Runtime.hold`, `Held`, `HeldAt`: what is held, the state, the runtime, and the facts.
- `RtPre.hold`, `RtPre.unhold`: a call's precondition at the one runtime and at the other.
- `RtPostRel.hold`, `RtPostRel.unhold`: the same for what a call leaves.

What this does not give: a contract that says less than `RtPostRel` of the runtime at its end can lose the bytes there.
`OnceReturn` does. `HoldOnce.lean` has the form of `OnceCallSpec` that lifts.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-! ## The state and the runtime -/

/-- **What is held**: the bytes `F`, which stay as in the memory `d₀`; the live heap blocks `L` whose bytes are among
them; and the threads that the runtime names, their thread-local storage `tls` and their records `thr`. -/
structure HoldSet where
  F : BitVec 64 → Prop
  L : List (BitVec 64 × Nat)
  d₀ : DataMem
  tls : Nat → BitVec 64
  thr : Nat → BitVec 64

/-- The state `σ` that also owns the bytes `H.F` and does not show the blocks `H.L`. -/
def RtState.hold (σ : RtState) (H : HoldSet) : RtState :=
  { σ with own := fun q ↦ σ.own q ∨ H.F q, live := σ.live.filter fun b ↦ decide (b ∉ H.L) }

/-- **`H` is held** in the memory `d` with the runtime at `σ`:

- `same`: the bytes are as in `d₀`;
- `mapped`, `hole`: there each is data memory, or a byte of the hole that is not;
- `own`: they are none of the runtime's, but for the hole's, which `σ` may name while they are unmapped;
- `vis`: they are in no live block but those of `L`;
- `hid`: the blocks of `L` are live, not empty, and made of held data memory;
- `disj`: the live blocks are apart;
- `threads`: the threads are the same. -/
structure Held (H : HoldSet) (σ : RtState) (d : DataMem) : Prop where
  same : ∀ q, H.F q → d.get? q = H.d₀.get? q
  mapped : ∀ q, H.F q → ¬ InHole q → (H.d₀.get? q).isSome
  hole : ∀ q, H.F q → InHole q → (H.d₀.get? q).isNone
  own : ∀ q, H.F q → ¬ InHole q → ¬ σ.own q
  vis : ∀ b ∈ σ.live, b ∉ H.L → ∀ i < b.2, ¬ H.F (b.1 + BitVec.ofNat 64 i)
  hid : ∀ b ∈ H.L, b ∈ σ.live ∧ (NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64) ∧
    ∀ i < b.2, H.F (b.1 + BitVec.ofNat 64 i) ∧ ¬ InHole (b.1 + BitVec.ofNat 64 i)
  disj : LiveDisjoint σ
  threads : σ.tls = H.tls ∧ σ.thr = H.thr

/-- **The runtime `rt` that also owns the bytes `H.F`**, which stay as in `H.d₀`, and does not show the blocks `H.L`. -/
def Runtime.hold (rt : Runtime) (H : HoldSet) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := ∃ r : RtState, σ = r.hold H ∧ rt.Inv r d ∧ Held H r d
  inv_frame := by
    rintro _ d d' ⟨r, rfl, h, hH⟩ hd
    exact ⟨r, rfl, rt.inv_frame r d d' h fun p hp ↦ hd p (.inl hp),
      { hH with same := fun q hq ↦ (hd q (.inr hq)).trans (hH.same q hq) }⟩
  inv_rec := by
    rintro _ d ⟨r, rfl, h, -⟩ i hi ht
    obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec r d h i hi ht
    exact ⟨fun q hq ↦ .inl (h1 q hq), v, h2, h3, fun hv ↦ ⟨fun q hq ↦ .inl ((h4 hv).1 q hq), (h4 hv).2⟩⟩
  inv_tls := by
    rintro _ _ d ⟨r, rfl, h, -⟩ ⟨r', rfl, h', -⟩
    exact rt.inv_tls r r' d h h'

/-- What `H` says of the runtime's state: the blocks of `H.L` are live, no other live block has a held byte, and the
threads are those of `H`. -/
def HoldSet.LiveOk (H : HoldSet) (σ : RtState) : Prop :=
  (∀ l ∈ H.L, l ∈ σ.live) ∧ (∀ l ∈ σ.live, l ∉ H.L → ∀ i < l.2, ¬ H.F (l.1 + BitVec.ofNat 64 i)) ∧
    σ.tls = H.tls ∧ σ.thr = H.thr

/-- The held bytes of the hole. -/
def HoldSet.holes (H : HoldSet) : HoldSet :=
  { H with F := fun q ↦ H.F q ∧ InHole q, L := [] }

/-- The runtime `rt` whose states meet `X`. -/
def Runtime.watch (rt : Runtime) (X : RtState → Prop) : Runtime :=
  { rt with
    Inv := fun σ d ↦ rt.Inv σ d ∧ X σ
    inv_frame := fun σ d d' h hd ↦ ⟨rt.inv_frame σ d d' h.1 hd, h.2⟩
    inv_rec := fun σ d h ↦ rt.inv_rec σ d h.1
    inv_tls := fun σ σ' d h h' ↦ rt.inv_tls σ σ' d h.1 h'.1 }

section
variable {H : HoldSet} {d d' : DataMem} {σ σ' : RtState} {b : BitVec 64 × Nat}

/-- A live block that the held runtime shows. -/
theorem mem_hold : b ∈ (σ.hold H).live ↔ b ∈ σ.live ∧ b ∉ H.L := by simp [RtState.hold]

/-- The byte `q` of a range, as its base and an offset. -/
theorem range_offset {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem inRange_offset {a : BitVec 64} {i n : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem isNone_not_some {q : BitVec 64} (hn : (d.get? q).isNone) (hs : (d.get? q).isSome) : False := by
  rw [Option.isNone_iff_eq_none.mp hn] at hs
  cases hs

/-- A held byte that is data memory is not one of the hole. -/
theorem Held.not_hole (h : Held H σ d) {q : BitVec 64} (hq : H.F q) (hs : (d.get? q).isSome) : ¬ InHole q :=
  fun hh ↦ isNone_not_some (h.hole q hq hh) (h.same q hq ▸ hs)

theorem Held.isSome (h : Held H σ d) {q : BitVec 64} (hq : H.F q) (hh : ¬ InHole q) : (d.get? q).isSome := by
  rw [h.same q hq]
  exact h.mapped q hq hh

theorem Held.isNone (h : Held H σ d) {q : BitVec 64} (hq : H.F q) (hh : InHole q) : (d.get? q).isNone := by
  rw [h.same q hq]
  exact h.hole q hq hh

/-- A held byte that a call may take is one of the hole. -/
theorem Held.new_hole (h : Held H σ d) {q : BitVec 64} (hq : H.F q) (hn : σ.own q ∨ (d.get? q).isNone) : InHole q :=
  Classical.byContradiction fun hh ↦ hn.elim (h.own q hq hh) fun hn ↦ isNone_not_some hn (h.isSome hq hh)

/-- A held byte is in no live block that the runtime shows. -/
theorem Held.not_live (h : Held H σ d) (hb : b ∈ σ.live) (hL : b ∉ H.L) {q : BitVec 64} (hq : H.F q) :
    ¬ InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨i, hi, rfl⟩ := range_offset hin
  exact h.vis b hb hL i hi hq

/-- A block with a byte that is not held is none of the hidden ones. -/
theorem Held.not_hidden (h : Held H σ d) (hF : ∀ i < b.2, ¬ H.F (b.1 + BitVec.ofNat 64 i)) : b ∉ H.L := fun hb ↦
  have h1 := h.hid b hb
  hF 0 h1.2.1.2.2.2.1 (h1.2.2 0 h1.2.1.2.2.2.1).1

/-- **`H` is held after a step that calls nothing**: the runtime's state is the same, and the written bytes `W` are none
of `H.F`. -/
theorem Held.frame {W : BitVec 64 → Prop} (h : Held H σ d) (hs : SameOutside d d' W) (hW : ∀ q, H.F q → ¬ W q) :
    Held H σ d' :=
  { h with same := fun q hq ↦ (hs q (hW q hq)).trans (h.same q hq) }

/-- **What the end of a stage must say** so that `H` is still held there: the hole's bytes are unmapped, the blocks of
`H.L` are live, and no other live block has a held byte. -/
structure HoldEnd (H : HoldSet) (σ' : RtState) (d' : DataMem) : Prop where
  hole : ∀ q, H.F q → InHole q → (d'.get? q).isNone
  hid : ∀ b ∈ H.L, b ∈ σ'.live
  vis : ∀ b ∈ σ'.live, b ∉ H.L → ∀ i < b.2, ¬ H.F (b.1 + BitVec.ofNat 64 i)

theorem Held.toEnd (h : Held H σ d) : HoldEnd H σ d :=
  ⟨fun _ hq hh ↦ h.isNone hq hh, fun b hb ↦ (h.hid b hb).1, h.vis⟩

/-- **A stage holds `H`** if the runtime's memory after it, and the bytes that it writes, are in a set `N` with no held
data memory. For a `RunSeg`, `N` is `HeapByte` at the stage's start. -/
theorem Held.step {N : BitVec 64 → Prop} (hF : Held H σ d) (hN : ∀ q, H.F q → ¬ InHole q → ¬ N q)
    (hown : ∀ q, σ'.own q → N q) (hs : SameOutside d d' N) (hd : LiveDisjoint σ') (ht : SameThreads σ σ')
    (he : HoldEnd H σ' d') :
    Held H σ' d' where
  same q hq := by
    by_cases hh : InHole q
    · rw [Option.isNone_iff_eq_none.mp (he.hole q hq hh), Option.isNone_iff_eq_none.mp (hF.hole q hq hh)]
    · exact (hs q (hN q hq hh)).trans (hF.same q hq)
  mapped := hF.mapped
  hole := hF.hole
  own q hq hh ho := hN q hq hh (hown q ho)
  vis := he.vis
  hid b hb := ⟨he.hid b hb, (hF.hid b hb).2⟩
  disj := hd
  threads := ⟨ht.1.trans hF.threads.1, ht.2.trans hF.threads.2⟩

/-- **Fewer bytes**: a set `F'` of held bytes, which has none of the blocks `H.L` that `L'` leaves out. -/
theorem Held.mono {H' : HoldSet} (h : Held H σ d) (hs : ∀ q, H'.F q → H.F q) (hd : H'.d₀ = H.d₀)
    (ht : H'.tls = H.tls ∧ H'.thr = H.thr)
    (hL : ∀ b ∈ H'.L, b ∈ H.L ∧ ∀ i < b.2, H'.F (b.1 + BitVec.ofNat 64 i))
    (hoff : ∀ b ∈ H.L, b ∉ H'.L → ∀ i < b.2, ¬ H'.F (b.1 + BitVec.ofNat 64 i)) : Held H' σ d where
  same q hq := hd ▸ h.same q (hs q hq)
  mapped q hq := hd ▸ h.mapped q (hs q hq)
  hole q hq := hd ▸ h.hole q (hs q hq)
  own q hq := h.own q (hs q hq)
  vis b hb hn i hi hq := by
    by_cases hbL : b ∈ H.L
    · exact hoff b hbL hn i hi hq
    · exact h.vis b hb hbL i hi (hs _ hq)
  hid b hb :=
    have h1 := h.hid b (hL b hb).1
    ⟨h1.1, h1.2.1, fun i hi ↦ ⟨(hL b hb).2 i hi, (h1.2.2 i hi).2⟩⟩
  disj := h.disj
  threads := ⟨h.threads.1.trans ht.1.symm, h.threads.2.trans ht.2.symm⟩

theorem hold_live_eq (h : σ'.live = σ.live) : (σ'.hold H).live = (σ.hold H).live := by simp [RtState.hold, h]

theorem hold_live_cons (h : σ'.live = b :: σ.live) (hb : b ∉ H.L) : (σ'.hold H).live = b :: (σ.hold H).live := by
  simp [RtState.hold, h, hb]

theorem filter_erase {p : BitVec 64 × Nat → Bool} (hb : p b = true) :
    ∀ l : List (BitVec 64 × Nat), (l.erase b).filter p = (l.filter p).erase b
  | [] => rfl
  | a :: l => by
    by_cases ha : a = b
    · subst ha
      simp [hb]
    · rw [List.erase_cons_tail (by simpa using ha)]
      by_cases hp : p a = true
      · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp, List.erase_cons_tail (by simpa using ha),
          filter_erase hb l]
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg hp, filter_erase hb l]

theorem hold_live_erase (h : σ'.live = σ.live.erase b) (hb : b ∉ H.L) :
    (σ'.hold H).live = (σ.hold H).live.erase b := by
  simp only [RtState.hold, h]
  exact filter_erase (by simpa using hb) _

theorem hold_live_replace {b0 : BitVec 64 × Nat} (h : σ'.live = b :: σ.live.erase b0) (hb : b ∉ H.L) (hb0 : b0 ∉ H.L) :
    (σ'.hold H).live = b :: (σ.hold H).live.erase b0 := by
  simp only [RtState.hold, h]
  rw [List.filter_cons_of_pos (by simpa using hb), filter_erase (by simpa using hb0)]

end

/-! ## At a call -/

section
variable [Kraken.Labels]

/-- **`H` at a call** from `m` with the runtime at `σ` and `S` bytes of stack: held, off the call's stack and off the
runtime's GOT slots. -/
structure HeldAt (H : HoldSet) (S : Nat) (σ : RtState) (m : MachineData) : Prop extends Held H σ m.dmem where
  stack : ∀ q, H.F q → ¬ scratchRet m S q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ H.F (gotAddr l + BitVec.ofNat 64 i)

variable {rt : Runtime} {H : HoldSet} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {G Rel : BitVec 64 → Prop}
  {d : DataMem}

/-- A held byte is off the scratch stack. -/
theorem HeldAt.not_scratch (h : HeldAt H S σ m) {q : BitVec 64} (hq : H.F q) : ¬ scratch m S q := fun hs ↦
  h.stack q hq (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _))

omit [Kraken.Labels] in
theorem liveApart_hold (h : LiveApart σ d) (hH : Held H σ d) : LiveApart (σ.hold H) d :=
  ⟨fun b hb i hi ho ↦ ho.elim (h.1 b (mem_hold.mp hb).1 i hi) (hH.vis b (mem_hold.mp hb).1 (mem_hold.mp hb).2 i hi),
    h.2.1.filter _, fun b hb ↦ h.2.2 b (mem_hold.mp hb).1⟩

omit [Kraken.Labels] in
theorem liveApart_unhold (h : LiveApart (σ.hold H) d) (hH : Held H σ d) : LiveApart σ d := by
  refine ⟨fun b hb i hi ho ↦ ?_, hH.disj, fun b hb ↦ ?_⟩
  · by_cases hL : b ∈ H.L
    · have h1 := (hH.hid b hL).2.2 i hi
      exact hH.own _ h1.1 h1.2 ho
    · exact h.1 b (mem_hold.mpr ⟨hb, hL⟩) i hi (.inl ho)
  · by_cases hL : b ∈ H.L
    · have h1 := (hH.hid b hL).2
      exact ⟨fun i hi ↦ hH.isSome (h1.2 i hi).1 (h1.2 i hi).2, h1.1⟩
    · exact h.2.2 b (mem_hold.mpr ⟨hb, hL⟩)

theorem gotSlots_hold (h : GotSlots σ d) (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ H.F (gotAddr l + BitVec.ofNat 64 i)) :
    GotSlots (σ.hold H) d :=
  ⟨fun l hl ↦ ⟨(h.1 l hl).1, (h.1 l hl).2.1, fun i hi ho ↦ ho.elim ((h.1 l hl).2.2 i hi) (hg l hl i hi)⟩,
    fun b hb ↦ h.2.1 b (mem_hold.mp hb).1, h.2.2⟩

theorem gotSlots_unhold (h : GotSlots (σ.hold H) d) (hH : Held H σ d) :
    GotSlots σ d ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ H.F (gotAddr l + BitVec.ofNat 64 i) := by
  have hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ H.F (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hf ↦ (h.1 l hl).2.2 i hi (.inr hf)
  refine ⟨⟨fun l hl ↦ ⟨(h.1 l hl).1, (h.1 l hl).2.1, fun i hi ho ↦ (h.1 l hl).2.2 i hi (.inl ho)⟩, fun b hb ↦ ?_,
    h.2.2⟩, hg⟩
  by_cases hL : b ∈ H.L
  · intro l hl i hi hin
    obtain ⟨j, hj, he⟩ := range_offset hin
    exact hg l hl i hi (he ▸ ((hH.hid b hL).2.2 j hj).1)
  · exact h.2.1 b (mem_hold.mpr ⟨hb, hL⟩)

/-- **A call's precondition at the runtime that holds `H`.** -/
theorem RtPre.hold (h : RtPre rt S σ m) (hF : HeldAt H S σ m) : RtPre (rt.hold H) S (σ.hold H) m := by
  obtain ⟨h1, h2, h3, h6, h7, h10⟩ := h
  exact ⟨h1, ⟨σ, rfl, h2, hF.toHeld⟩, liveApart_hold h3 hF.toHeld,
    fun q hq ho ↦ ho.elim (h6 q hq) fun hf ↦ hF.stack q hf hq, gotSlots_hold h7 hF.got, h10⟩

/-- **At a call from the runtime that holds `H`, it is held.** -/
theorem RtPre.unhold (h : RtPre (rt.hold H) S σ m) : ∃ r : RtState, σ = r.hold H ∧ RtPre rt S r m ∧ HeldAt H S r m := by
  obtain ⟨h1, ⟨r, rfl, h2, hH⟩, h3, h6, h7, h10⟩ := h
  obtain ⟨h8, h9⟩ := gotSlots_unhold h7 hH
  exact ⟨r, rfl, ⟨h1, h2, liveApart_unhold h3 hH, fun q hq ho ↦ h6 q hq (.inl ho), h8, h10⟩,
    { toHeld := hH, stack := fun q hf hq ↦ h6 q hq (.inr hf), got := h9 }⟩

/-! ## After a call -/

/-- **`H` is held after a call** that gives the runtime no byte of it, if its end is as `HoldEnd` says. -/
theorem RtPostRel.held (h : RtPostRel rt S σ σ' G Rel m m') (hF : HeldAt H S σ m) (hG : ∀ q, H.F q → ¬ G q)
    (he : HoldEnd H σ' m'.dmem) : Held H σ' m'.dmem := by
  obtain ⟨-, -, ⟨-, h5, -⟩, h7, h8, -, h9⟩ := h
  refine hF.toHeld.step (N := fun q ↦ σ.own q ∨ scratch m S q ∨ G q ∨ (m.dmem.get? q).isNone) (fun q hq hh hx ↦ ?_)
    (fun q ho ↦ ?_) h7 h5 h9 he
  · rcases hx with hx | hx | hx | hx
    · exact hF.own q hq hh hx
    · exact hF.not_scratch hq hx
    · exact hG q hq hx
    · exact isNone_not_some hx (hF.isSome hq hh)
  · rcases h8 q ho with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inr hx))
    · exact .inr (.inr (.inl hx))

/-- **What a call leaves, at the runtime that holds `H`**: from what it leaves at `rt`, if the caller gives no byte of
`H.F` and the call's end is as `HoldEnd` says. -/
theorem RtPostRel.hold (h : RtPostRel rt S σ σ' G Rel m m') (hF : HeldAt H S σ m) (hG : ∀ q, H.F q → ¬ G q)
    (he : HoldEnd H σ' m'.dmem) : RtPostRel (rt.hold H) S (σ.hold H) (σ'.hold H) G Rel m m' := by
  have hH := RtPostRel.held h hF hG he
  obtain ⟨⟨h1, h2⟩, h3, h4, h7, h8, h9, h12⟩ := h
  exact ⟨⟨h1, fun q hq ↦ h2 q fun hx ↦ hq (hx.imp_left .inl)⟩, ⟨σ', rfl, h3, hH⟩, liveApart_hold h4 hH,
    fun q hq ↦ h7 q fun hx ↦ hq (hx.imp_left .inl),
    fun q hx ↦ hx.elim (fun hx ↦ (h8 q hx).imp_left .inl) fun hx ↦ .inl (.inr hx), gotSlots_hold h9 hF.got, h12⟩

/-- **What a call from the runtime that holds `H` leaves, at `rt`**, with `H` held after it. -/
theorem RtPostRel.unhold (h : RtPostRel (rt.hold H) S (σ.hold H) σ' G Rel m m') (hF : HeldAt H S σ m) :
    ∃ r : RtState, σ' = r.hold H ∧ RtPostRel rt S σ r G Rel m m' ∧ Held H r m'.dmem := by
  obtain ⟨⟨h1, h2⟩, ⟨r, rfl, h3, hH⟩, h4, h7, h8, h9, h12⟩ := h
  have hs : ∀ q, H.F q → m'.dmem.get? q = m.dmem.get? q := fun q hf ↦ (hH.same q hf).trans (hF.same q hf).symm
  refine ⟨r, rfl, ⟨⟨h1, fun q hq hm ↦ ?_⟩, h3, liveApart_unhold h4 hH, fun q hq ↦ ?_, fun q ho ↦ ?_,
    (gotSlots_unhold h9 hH).1, h12⟩, hH⟩
  · by_cases hf : H.F q
    · rw [hs q hf]
      exact hm
    · exact h2 q (fun hx ↦ hq (hx.imp_left fun hx ↦ hx.resolve_right hf)) hm
  · by_cases hf : H.F q
    · exact hs q hf
    · exact h7 q fun hx ↦ hq (hx.imp_left fun hx ↦ hx.resolve_right hf)
  · by_cases hf : H.F q
    · exact .inr (.inl (hF.isNone hf (hH.new_hole hf (.inl ho))))
    · exact (h8 q (.inl ho)).imp_left fun hx ↦ hx.resolve_right hf

/-- **`H` at a call inside another one**: the inner call's stack is in the outer one's. -/
theorem HeldAt.inner {S' : Nat} (hF : HeldAt H S σ m) (h : Held H σ' m'.dmem)
    (hs : ∀ q, scratchRet m' S' q → scratchRet m S q) : HeldAt H S' σ' m' :=
  { toHeld := h, stack := fun q hq hx ↦ hF.stack q hq (hs q hx), got := hF.got }

omit [Kraken.Labels] in
/-- The held runtime keeps a live block only if `rt` does, and `rt` keeps the hidden ones. -/
theorem keepsLive_unhold (h : KeepsLive (σ.hold H) (σ'.hold H)) (hH : Held H σ' d) : KeepsLive σ σ' := fun b hb ↦ by
  by_cases hL : b ∈ H.L
  · exact (hH.hid b hL).1
  · exact (mem_hold.mp (h b (mem_hold.mpr ⟨hb, hL⟩))).1

end

end

#guard_axioms RtPre.hold
#guard_axioms RtPre.unhold
#guard_axioms RtPostRel.hold
#guard_axioms RtPostRel.unhold
#guard_axioms RtPostRel.held
#guard_axioms Held.step

end ProverAsm.Runtime
