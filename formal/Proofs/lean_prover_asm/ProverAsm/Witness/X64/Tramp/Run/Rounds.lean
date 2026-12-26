module

public import ProverAsm.Witness.X64.Tramp.Run.LanesCall
public import Elf.X64.Sym.Div
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a block task's rounds

After `block`'s first loop (`c507`), the `lanes` closure commits segment `0` (`c507_step`, to
`c557`); then, round by round (`RoundSpec`, `c586_step`), the state goes through Keccak-f's rounds
`1` to `24 − depth`, and after each round `r` with `depth ∣ r` the `lanes` closure commits segment
`r / depth` (`c718_step`, the divisions by `step_div`, to `c747`). The loop ends at the frees
(`c26`) with block `t` of every slot of the column the model's.

The facts:
- `PR`: the block task's, the state and `u` live, the last round `24 − depth`;
- `P557`, `P586`, `P718`, `P747`: the state and `u` after the rounds so far (`StU`), the segments
  committed (`SegDone`), the round (ghost `39`), at `c718` its quotient and remainder by `depth`
  (ghosts `40`, `41`).
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes
open ProverAsm.Model.KeccakGkr.Witness (states blockInputs)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The round (ghost `39`). -/
def rnd (g : Nat → BitVec 64) : Nat := (g 39).toNat

section
variable [Kraken.Labels]

/-- A block task's facts in its rounds, but the rounds' own: the block's, the state and `u` live,
the last round `24 − depth` (ghost `42`). -/
def PR (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ g 32 ≠ 0 ∧ g 38 ≠ 0 ∧ RtNow x [(g 38, blockBytes), (g 32, blockBytes)] d.dmem ∧
    g 42 = BitVec.ofNat 64 (24 - x.depth)

/-- After the first `lanes` (`c557`): the inputs sliced, segment `0` committed. -/
def P557 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR x g d ∧ StU x g 0 d.dmem ∧ SegDone x (g 25).toNat 1 d.dmem

/-- The rounds' facts at `c586`, `c718` and `c747`: the state plus `32` (ghost `43`), the round
`r` between `1` and the last, the state and `u` after `n` rounds, the segments `mm < M`
committed. -/
def PL (x : Ctx) (g : Nat → BitVec 64) (n M : Nat) (d : MachineData) : Prop :=
  PR x g d ∧ g 43 = g 32 + 32#64 ∧ 1 ≤ rnd g ∧ rnd g ≤ 24 - x.depth ∧ StU x g n d.dmem ∧
    SegDone x (g 25).toNat M d.dmem

/-- At a round's start (`c586`): `r − 1` rounds done, the segments of the rounds before `r`. -/
def P586 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g (rnd g - 1) ((rnd g - 1) / x.depth + 1) d

/-- At a round's end (`c718`): round `r` done, its quotient and remainder by `depth`. -/
def P718 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g (rnd g) ((rnd g - 1) / x.depth + 1) d ∧
    g 40 = BitVec.ofNat 64 (rnd g / x.depth) ∧ g 41 = BitVec.ofNat 64 (rnd g % x.depth)

/-- After a round's `lanes` (`c747`): segment `r / depth` committed too. -/
def P747 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g (rnd g) (rnd g / x.depth + 1) d

end

/-! ## The shape -/

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.depth_pos (hx : Ok x) : 0 < x.depth := hx.depth_eq ▸ hx.valid.depth_pos

theorem Ok.depth_dvd (hx : Ok x) : x.depth ∣ 24 := hx.depth_eq ▸ hx.valid.depth_dvd

theorem Ok.depth_le (hx : Ok x) : x.depth ≤ 24 := Nat.le_of_dvd (by decide) hx.depth_dvd

/-- The slots: `25` per segment, `24 / depth` segments. -/
theorem Ok.slots_seg (hx : Ok x) : x.slots = 25 * (24 / x.depth) := by
  rw [hx.slots_eq, hx.depth_eq]; rfl

/-- The last round is a segment's start. -/
theorem Ok.last_mod (hx : Ok x) : (24 - x.depth) % x.depth = 0 := by
  obtain ⟨c, hc⟩ := hx.depth_dvd
  have := hx.depth_pos
  rw [show 24 - x.depth = x.depth * (c - 1) by rw [Nat.mul_sub_one, ← hc]]
  exact Nat.mul_mod_right _ _

/-- The last round's segment is the last one. -/
theorem Ok.last_div (hx : Ok x) : (24 - x.depth) / x.depth + 1 = 24 / x.depth := by
  obtain ⟨c, hc⟩ := hx.depth_dvd
  have := hx.depth_pos
  rw [show 24 - x.depth = x.depth * (c - 1) by rw [Nat.mul_sub_one, ← hc], hc,
    Nat.mul_div_cancel_left _ this, Nat.mul_div_cancel_left _ this]
  have : 0 < c := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hc; omega
  omega

/-! ## The ghosts below `39` -/

/-- Ghosts that agree below `39`: the block's, the task's and the frame's. -/
def LowEq (g g' : Nat → BitVec 64) : Prop := ∀ j < 39, g' j = g j

theorem PB0.congr {g g' : Nat → BitVec 64} (he : LowEq g g') {d : MachineData} (h : PB0 x g d) :
    PB0 x g' d := by
  simp only [PB0, BaseG, FrameG, TaskG, BlockG, he 20 (by omega), he 21 (by omega),
    he 22 (by omega), he 23 (by omega), he 24 (by omega), he 25 (by omega), he 26 (by omega),
    he 28 (by omega), he 29 (by omega), he 30 (by omega), he 31 (by omega), he 33 (by omega),
    he 34 (by omega), he 35 (by omega), he 37 (by omega)] at h ⊢
  exact h

theorem PR.congr {g g' : Nat → BitVec 64} (he : LowEq g g') (h42 : g' 42 = g 42) {d : MachineData}
    (h : PR x g d) : PR x g' d := by
  obtain ⟨h0, h32, h38, hrt, hl⟩ := h
  exact ⟨h0.congr he, by rw [he 32 (by omega)]; exact h32, by rw [he 38 (by omega)]; exact h38,
    by rw [he 32 (by omega), he 38 (by omega)]; exact hrt, by rw [h42]; exact hl⟩

omit [Kraken.Labels] in
theorem StU.congr {g g' : Nat → BitVec 64} (he : LowEq g g') {r : Nat} {d : DataMem}
    (h : StU x g r d) : StU x g' r d := by
  simp only [StU, blk, he 25 (by omega), he 32 (by omega), he 38 (by omega)] at h ⊢
  exact h

/-- The ghosts after an edge or a call whose `σ` sets only ghosts from `39`, no result among them. -/
theorem lowEq_gOf {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 39 ≤ q.1) (env : Env) :
    LowEq env.vars (gOf σ env) := fun j hj ↦ by
  have : σ.lookup j = none := by
    cases h : σ.lookup j with
    | none => rfl
    | some v => exact absurd (hσ _ (lookup_mem h)) (by omega)
  simp only [gOf, sv, this, Option.getD_none, Sym.eval]

/-! ## Bytes of the column -/

/-- A byte of a word of the column, slot `s`, block `t`, word `i`, as a number. -/
theorem Ok.colAddr_toNat (hx : Ok x) {s t i j : Nat} (hs : s < x.slots) (ht : t < x.nBlocks)
    (hi : i < 512) (hj : j < 8) :
    (x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * t + i)) + BitVec.ofNat 64 j).toNat =
      x.col.toNat + (8 * (s * x.n + 512 * t + i) + j) := by
  have hn := hx.hn
  have hnw := hx.colNoWrap
  unfold NoWrap at hnw
  have : (s + 1) * x.n ≤ x.slots * x.n := Nat.mul_le_mul_right _ hs
  rw [Nat.succ_mul] at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]

/-- **The column's words are distinct**: two bytes of words of the column are equal only for the
same slot, block, word and byte. -/
theorem Ok.colAddr_inj (hx : Ok x) {s t i j s' t' i' j' : Nat} (hs : s < x.slots)
    (ht : t < x.nBlocks) (hi : i < 512) (hj : j < 8) (hs' : s' < x.slots) (ht' : t' < x.nBlocks)
    (hi' : i' < 512) (hj' : j' < 8)
    (h : x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * t + i)) + BitVec.ofNat 64 j =
      x.col + BitVec.ofNat 64 (8 * (s' * x.n + 512 * t' + i')) + BitVec.ofNat 64 j') :
    s = s' ∧ t = t' ∧ i = i' ∧ j = j' := by
  have e := congrArg BitVec.toNat h
  rw [hx.colAddr_toNat hs ht hi hj, hx.colAddr_toNat hs' ht' hi' hj', hx.hn] at e
  rw [Nat.mul_left_comm s 512, Nat.mul_left_comm s' 512] at e
  obtain ⟨e3, rfl, rfl⟩ : s * x.nBlocks + t = s' * x.nBlocks + t' ∧ i = i' ∧ j = j' := by omega
  have ht2 : t = t' := by
    have := congrArg (· % x.nBlocks) e3
    simpa [Nat.mul_comm s, Nat.mul_comm s', Nat.mul_add_mod, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt ht'] using this
  subst ht2
  have hpos : 0 < x.nBlocks := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hpos (by omega), rfl, rfl, rfl⟩

omit [Kraken.Labels] in
/-- A destination word's byte, as a byte of the column. -/
theorem lanesDst_byte (col : BitVec 64) (n t mm l w z j : Nat) :
    lanesDst col n t mm l w z + BitVec.ofNat 64 j =
      col + BitVec.ofNat 64 (8 * ((25 * mm + l) * n + 512 * t + (64 * w + z))) +
        BitVec.ofNat 64 j := by
  unfold lanesDst
  rw [show (25 * mm + l) * n + 512 * t + 64 * w + z = (25 * mm + l) * n + 512 * t + (64 * w + z)
    by omega]

omit [Kraken.Labels] in
/-- A byte of the destination runs, as a byte of a word of the column. -/
theorem dsts_byte {col : BitVec 64} {n t mm : Nat} {p : BitVec 64} (h : LanesDsts col n t mm p) :
    ∃ l < 25, ∃ i < 512, ∃ j < 8,
      p = col + BitVec.ofNat 64 (8 * ((25 * mm + l) * n + 512 * t + i)) + BitVec.ofNat 64 j := by
  obtain ⟨l, hl, w, hw, hp⟩ := h
  obtain ⟨q, hq, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  refine ⟨l, hl, 64 * w + q / 8, by omega, q % 8, by omega, ?_⟩
  unfold lanesDst
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

omit [Kraken.Labels] in
/-- A byte of block `t`'s words, as a byte of a word of the column. -/
theorem colBlock_byte {col : BitVec 64} {n slots t : Nat} {p : BitVec 64}
    (h : ColBlock col n slots t p) :
    ∃ s < slots, ∃ i < 512, ∃ j < 8,
      p = col + BitVec.ofNat 64 (8 * (s * n + 512 * t + i)) + BitVec.ofNat 64 j := by
  obtain ⟨s, hs, hp⟩ := h
  obtain ⟨q, hq, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  refine ⟨s, hs, q / 8, by omega, q % 8, by omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

/-! ## The facts survive writes elsewhere -/

/-- **The committed segments survive** a write off the column. -/
theorem SegDone.frame {t M : Nat} {d d' : DataMem} (hx : Ok x) (ht : t < x.nBlocks)
    (hM : 25 * M ≤ x.slots) (h : SegDone x t M d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ InRange x.col (8 * (x.slots * x.n)) p) : SegDone x t M d' :=
  fun mm hmm l hl w hw z hz ↦ (h mm hmm l hl w hw z hz).of_sameOutside hs fun j hj _ hp ↦ hW _ hp (by
    rw [lanesDst_byte]; exact hx.colWord_in ht (by omega) (by omega) hj)

/-- **The column's finished blocks survive** a write in block `t` or off the column. -/
theorem ColDone.frameBlock {a t : Nat} {d d' : DataMem} (hx : Ok x) (ht : t < x.nBlocks)
    (h : ColDone x a t d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ColBlock x.col x.n x.slots t p ∨ ¬ InRange x.col (8 * (x.slots * x.n)) p) :
    ColDone x a t d' :=
  fun t' h1 h2 s hs' i hi ↦ (h t' h1 h2 s hs' i hi).of_sameOutside hs fun j hj _ hp ↦ by
    rcases hW _ hp with hb | hb
    · exact hx.colBlock_disj ht (by omega) (by omega) hb hs' hi hj rfl
    · exact hb (hx.colWord_in (by omega) hs' hi hj)

/-- **A block done**: its segments, all `24 / depth` of them, are block `t` of every slot. -/
theorem ColDone.succ {a t : Nat} {d : DataMem} (hx : Ok x) (h : ColDone x a t d)
    (hseg : SegDone x t (24 / x.depth) d) : ColDone x a (t + 1) d := by
  intro t' h1 h2 s hs i hi
  by_cases ht : t' < t
  · exact h t' h1 ht s hs i hi
  obtain rfl : t' = t := by omega
  have hsl := hx.slots_seg
  obtain ⟨mm, l, hl, rfl⟩ : ∃ mm l, l < 25 ∧ s = 25 * mm + l := ⟨s / 25, s % 25, by omega, by omega⟩
  obtain ⟨w, z, hw, hz, rfl⟩ : ∃ w z, w < 8 ∧ z < 64 ∧ i = 64 * w + z :=
    ⟨i / 64, i % 64, by omega, by omega, by omega⟩
  have := hseg mm (by omega) l hl w hw z hz
  unfold lanesDst at this
  rwa [show (25 * mm + l) * x.n + 512 * t' + 64 * w + z = (25 * mm + l) * x.n + 512 * t' + (64 * w + z)
    by omega, show (25 * mm + l) * x.n + (512 * t' + 64 * w + z) =
      (25 * mm + l) * x.n + 512 * t' + (64 * w + z) by omega] at this


/-- **A segment committed**: the `lanes` closure's words for segment `mm` of block `t`, from the
state after `depth·mm` rounds, are the model's; the segments before it survive, their words in
other slots. -/
theorem Ok.segDone_add (hx : Ok x) {t mm : Nat} (ht : t < x.nBlocks) (hmm : 25 * (mm + 1) ≤ x.slots)
    {stb : BitVec 64} {m m' : MachineData}
    (hbuf : BufIs m.dmem stb 12800
      (states (blockInputs (decodeInputs x.inp x.nInputs x.m0.dmem) t) (x.depth * mm)).1)
    (hseg : SegDone x t mm m.dmem) (hpost : LanesPost x.S' x.col stb x.n t mm m m')
    (hscr : ∀ p, scratch m x.S' p → ¬ InRange x.col (8 * (x.slots * x.n)) p) :
    SegDone x t (mm + 1) m'.dmem := by
  intro mm' hmm' l hl w hw z hz
  by_cases hlt : mm' < mm
  · refine (hseg mm' hlt l hl w hw z hz).of_sameOutside hpost.2.1 fun j hj _ hp ↦ ?_
    rw [lanesDst_byte] at hp
    rcases hp with hp | hp
    · obtain ⟨l', hl', i', hi', j', hj', he⟩ := dsts_byte hp
      have := (hx.colAddr_inj (by omega) ht (by omega) hj (by omega) ht hi' hj' he).1
      omega
    · exact hscr _ hp (hx.colWord_in ht (by omega) (by omega) hj)
  obtain rfl : mm' = mm := by omega
  obtain ⟨v, hv, hbits⟩ := hpost.1 l hl w hw z hz
  have hsl : 25 * mm' + l < x.shape.slots := by rw [← hx.slots_eq]; omega
  have hb := ProverAsm.Witness.X64.Tramp.block_word hx.valid (g := t) (mm := mm') (l := l) (w := w)
    (z := z) (v := ⟨v⟩) (inputs := decodeInputs x.inp x.nInputs x.m0.dmem)
    (by rw [← hx.nBlocks_eq]; exact ht) hsl hl hw hz (fun c hc ↦ by
      have hk : 8 * (64 * l + c) + w < 12800 := by omega
      have hwd := (hbuf _ hk).2
      rw [hbits c hc, hwd, ← hx.depth_eq]
      simp)
    (fun _ ↦ 0) 0 (fun _ ↦ 0)
  show WordAt m'.dmem _ 8 (colVal x _).toNat
  rw [colVal, hx.n_eq, ← hb, ← hx.n_eq]
  exact hv

end

/-! ## The frame's bytes -/

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The state and `u` survive** a write off the runtime's memory at the entry and the unmapped. -/
theorem StU.frame (hx : Ok x) {g : Nat → BitVec 64} {r : Nat} {d d' : DataMem}
    (hrt : RtNow x [(g 38, blockBytes), (g 32, blockBytes)] d) (h : StU x g r d)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ x.σ0.own p ∧ ¬ Unm x.m0 p) : StU x g r d' := by
  have key : ∀ b ∈ [g 38, g 32], ∀ j < 12800, ∀ i < 8,
      ¬ W (b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
    intro b hb j hj i hi hw
    have hmem : (b, blockBytes) ∈ [(g 38, blockBytes), (g 32, blockBytes)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    have hin : InRange b blockBytes (b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_add (show 8 * j + i < 102400 by omega)
    rcases (hx.blockByte hrt hmem hin).1 with h' | h'
    · exact (hW _ hw).1 h'
    · exact (hW _ hw).2 h'
  exact ⟨fun j hj ↦ (h.1 j hj).of_sameOutside hs fun i hi _ ↦
      key _ (List.mem_cons_of_mem _ List.mem_cons_self) j hj i hi,
    fun j hj ↦ (h.2 j hj).of_sameOutside hs fun i hi _ ↦
      key _ List.mem_cons_self j hj i hi⟩

/-- A byte of the frame's region at an offset outside the ranges `lim` of region `4`. -/
theorem not_inLim4 {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64} {d : MachineData}
    (hnw : (g 20).toNat + 1320 ≤ 2 ^ 64) {lim : List (Nat × Nat × Nat)} {o : Nat} (ho : o < 1320)
    (hl : ∀ q ∈ lim, q.1 = 4 ∧ (q.2.2 ≤ o ∨ o < q.2.1)) :
    ¬ InLim (c.envAt k g d) lim (g 20 + BitVec.ofNat 64 o) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨h4, hlo⟩ := hl q hq
  rw [h4] at hb
  obtain ⟨rfl, -⟩ := region4 hrs hb
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- The writes of a leaf in the frame's region are on the claim's stack, off the runtime, the
column and the unmapped. -/
theorem Ok.limOff (hx : Ok x) {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64}
    {d : MachineData} (h20 : g 20 = x.fr - 8#64) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 4 ∧ q.2.2 ≤ 1320) {a : BitVec 64} (h : InLim (c.envAt k g d) lim a) :
    scratchRet x.m0 x.S a ∧ ¬ x.σ0.own a ∧ ¬ Unm x.m0 a ∧ OffRt x.σ0 x.T x.tbs x.off x.lines a ∧
      ¬ InRange x.col (8 * (x.slots * x.n)) a := by
  have hs : scratchRet x.m0 x.S a := by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    obtain ⟨h4, hhi⟩ := hl q hq
    rw [h4] at hb
    obtain ⟨rfl, -⟩ := region4 hrs hb
    exact hx.frameIn h20 (lo := q.2.1) (hi := q.2.2) hhi h1 h2
  have ho := hx.stackOff hs
  exact ⟨hs, ho.1, ho.2.1, ho.2.2, fun hc ↦ (hx.colOff a hc).1 hs⟩

omit [Host] in
/-- A byte of the frame's ranges `lim` is a byte of the frame's region. -/
theorem inLim_frame4 {env : Env} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 4 ∧ q.2.2 ≤ 1320) {a : BitVec 64} (h : InLim env lim a) :
    InLim env [(4, 0, 1320)] a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨h4, hhi⟩ := hl q hq
  exact ⟨(4, 0, 1320), List.mem_singleton_self _, b, sz, h4 ▸ hb, by simp only; omega,
    by simp only; omega⟩

/-- **At a call of the `lanes` closure** from a block task's cut, the leaf at `st1`: the call's
RSP, `LanesPre` for segment `mm` on the state, and the block task's facts at the leaf. The leaf
writes only the frame's ranges `lim`, which miss the task word (offset `144`). -/
theorem Ok.lanesLeaf (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k x.m0 48 x.Out (Hh x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs9)
    (hd : A.dirty = [(0, 0, 48), (4, 0, 1320)]) (hB : BaseG x g) (htk : TaskG x g)
    (hbg : BlockG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hlq : ∀ q ∈ lim, q.1 = 4 ∧ q.2.2 ≤ 1320 ∧ (q.2.2 ≤ 144 ∨ 152 ≤ q.2.1))
    (hgw : (⟨4, 144, 8, .var 25⟩ : Write) ∈ A.words)
    (hrsp : S.reg .rsp = some (.ptr 4 0)) (hrdi : S.reg .rdi = some (.var 37))
    (hrsi : S.reg .rsi = some (.ptr 4 144)) (hrcx : S.reg .rcx = some (.var 32))
    {mm r : Nat} (hrdx : (reg st1.data .rdx).toNat = mm) (hmm : 25 * (mm + 1) ≤ x.slots)
    (hrt : RtNow x [(g 38, blockBytes), (g 32, blockBytes)] st.data.dmem)
    (hcol : ColDone x x.start (g 25).toNat st.data.dmem) (hdf : st.data.df = false)
    (hstu : StU x g r st.data.dmem) (hseg : SegDone x (g 25).toNat mm st.data.dmem) :
    rspOf st1.data = x.fr - 8#64 ∧ KeptOff x.σ0.own x.m0.dmem st1.data.dmem ∧
      LanesPre x.S' x.cp (x.fr + 136#64) x.col (g 32) x.n (g 25).toNat mm st1.data ∧
      RtNow x [(g 38, blockBytes), (g 32, blockBytes)] st1.data.dmem ∧
      ColDone x x.start (g 25).toNat st1.data.dmem ∧ StU x g r st1.data.dmem ∧
      SegDone x (g 25).toNat mm st1.data.dmem ∧ st1.data.df = false := by
  obtain ⟨⟨f20, f21⟩, -, -, -, -, -⟩ := hB
  have tlt : (g 25).toNat < x.nBlocks := by have := htk.2.1; have := hx.stopLe; omega
  have tle : (g 25).toNat ≤ x.stop := Nat.le_of_lt htk.2.1
  have hW := hm.sameOutside_within hA.wf hlim
  have hl4 : ∀ q ∈ lim, q.1 = 4 ∧ q.2.2 ≤ 1320 := fun q hq ↦ ⟨(hlq q hq).1, (hlq q hq).2.1⟩
  have hoff : ∀ a, InLim (A.envAt k g st.data) lim a →
      scratchRet x.m0 x.S a ∧ ¬ x.σ0.own a ∧ ¬ Unm x.m0 a ∧ OffRt x.σ0 x.T x.tbs x.off x.lines a ∧
        ¬ InRange x.col (8 * (x.slots * x.n)) a :=
    fun a h ↦ hx.limOff hrs f20 hl4 h
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call hrs hm hrsp).trans f20
  have hrt1 := hrt.frame (hm.kept_ro hA.wf) hW fun a h ↦
    ⟨(hoff a h).2.1, (hoff a h).2.2.1, (hoff a h).2.2.2.1⟩
  have hcol1 := hcol.frame hx (by omega) hW fun a h ↦ (hoff a h).2.2.2.2
  have hstu1 := StU.frame hx hrt hstu hW fun a h ↦ ⟨(hoff a h).2.1, (hoff a h).2.2.1⟩
  have hseg1 := hseg.frame hx tlt (by omega) hW fun a h ↦ (hoff a h).2.2.2.2
  have hws := hx.wordsAtBase hA hrs hd f20 fun a h ↦ hx.cols_in tle h
  have hws1 : ∀ q ∈ x.ws, WordAt st1.data.dmem q.1 8 q.2 := fun q hq ↦
    (hws q hq).of_sameOutside hW fun i hi _ h ↦ (hx.wordByte hq hi).2.1 (hoff _ h).1
  have hb4 : (A.envAt k g st.data).base 4 = x.fr - 8#64 := by
    rw [(base_rs9 hrs).1, f20]
  have e136 : x.fr - 8#64 + BitVec.ofNat 64 144 = x.fr + 136#64 := by
    rw [show (144 : Nat) = 8 + 136 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have hnw4 : (g 20).toNat + 1320 ≤ 2 ^ 64 := by
    have := hx.frameNoWrap; rw [f20]; unfold NoWrap at this; exact this
  have hgp : WordAt st1.data.dmem (x.fr + 136#64) 8 (g 25).toNat := by
    have h0 := knownWord hA hgw rfl
    rw [hb4, e136] at h0
    refine h0.of_sameOutside hW fun i hi _ h ↦ ?_
    have e : x.fr + 136#64 + BitVec.ofNat 64 i = g 20 + BitVec.ofNat 64 (144 + i) := by
      rw [f20, ← e136, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at h
    exact not_inLim4 hrs hnw4 (o := 144 + i) (by omega)
      (fun q hq ↦ ⟨(hlq q hq).1, by have := (hlq q hq).2.2; omega⟩) h
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn, -⟩ := id hrt1
  have hstL : (g 32, blockBytes) ∈ σ.live := by rw [hlive]; simp
  obtain ⟨hstM, hstW, -⟩ := hrtσ.2.1.2.2 _ hstL
  have htab : TablesIn st1.data.dmem lanesTables := fun tb htb ↦ by
    have hmem : tb ∈ rdTables := List.mem_append_left _ (List.mem_append_right _ htb)
    obtain ⟨hby, hnw, hal⟩ := hx.tablesAt hA hrs hd f20 tle tb hmem
    refine ⟨fun i hi ↦ ?_, hnw, hal⟩
    rw [hW _ fun h ↦ (hx.tabOff _ ⟨tb, hmem, inRange_add hi⟩).1 (hoff _ h).1]
    exact hby i hi
  refine ⟨hr, hk1, hx.lanesPre hr hk1 hrtσ hown ?_ ?_ hrdx (hm.regs .rcx _ hrcx) hws1 hgp
    (fun i hi ↦ hborn (g 32, blockBytes) (by simp) i hi) hstM hstW tlt hmm htab (hm.df.trans hdf), hrt1, hcol1,
    hstu1, hseg1, hm.df.trans hdf⟩
  · exact (hm.regs .rdi _ hrdi).trans hbg.2.2.2.2
  · refine (hm.regs .rsi _ hrsi).trans ?_
    show (A.envAt k g st.data).base 4 + BitVec.ofInt 64 144 = _
    rw [hb4, ← e136]; rfl

/-- **After a call of the `lanes` closure**: what it did (`CallEff`), and the block task's facts,
segment `mm` committed too. -/
theorem Ok.lanesRet (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState} {S : SState}
    (hA : At2 k x.m0 48 x.Out (Hh x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs9) (hl : A.labels = labs)
    (hborn : A.born = []) (hB : BaseG x g) (htk : TaskG x g)
    (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = x.fr - 8#64)
    {mm : Nat} (hmm : 25 * (mm + 1) ≤ x.slots)
    (hrt : RtNow x [(g 38, blockBytes), (g 32, blockBytes)] st1.data.dmem)
    (hcol : ColDone x x.start (g 25).toNat st1.data.dmem)
    (hstu : StU x g (x.depth * mm) st1.data.dmem) (hseg : SegDone x (g 25).toNat mm st1.data.dmem)
    (hpost : LanesPost x.S' x.col (g 32) x.n (g 25).toNat mm st1.data st2.data)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p []
        (fun a ↦ LanesDsts x.col x.n (g 25).toNat mm a ∨ scratch st1.data x.S' a)
        st1.data st2.data (rtRel x.σ0.own) ∧
      RtNow x [(g 38, blockBytes), (g 32, blockBytes)] st2.data.dmem ∧
      ColDone x x.start (g 25).toNat st2.data.dmem ∧ StU x g (x.depth * mm) st2.data.dmem ∧
      SegDone x (g 25).toNat (mm + 1) st2.data.dmem ∧ st2.data.df = false := by
  have tlt : (g 25).toNat < x.nBlocks := by have := htk.2.1; have := hx.stopLe; omega
  obtain ⟨hsame, hsv, hdf⟩ := hpost.2
  have hscr : ∀ a, scratch st1.data x.S' a → scratchRet x.m0 x.S a := fun a h ↦
    hx.calleeRet hr (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)
  have hdst : ∀ a, LanesDsts x.col x.n (g 25).toNat mm a → InRange x.col (8 * (x.slots * x.n)) a :=
    fun a h ↦ hx.dst_col tlt hmm h
  have hoff : ∀ a, LanesDsts x.col x.n (g 25).toNat mm a ∨ scratch st1.data x.S' a →
      ¬ x.σ0.own a ∧ ¬ Unm x.m0 a ∧ OffRt x.σ0 x.T x.tbs x.off x.lines a := by
    rintro a (h | h)
    · have hc := hx.colOff a (hdst a h)
      refine ⟨hc.2.1, fun hu ↦ ?_, hc.2⟩
      obtain ⟨e, hj⟩ := eq_add_of_inRange (hdst a h)
      have := hx.colMapped _ hj
      unfold Unm at hu
      rw [← e, Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · exact hx.stackOff (hscr a h)
  refine ⟨hx.callEff hA hrs hl hborn hB hm hr hsame
      (K := fun _ ↦ False) ⟨hsv.1, fun p _ ↦ hsv.2 p⟩ (fun _ h ↦ h.elim) fun a h ↦ ?_,
    hrt.frame hsv.2 hsame hoff,
    hcol.frameBlock hx tlt hsame fun a h ↦ h.elim (fun h ↦ .inl (hx.dst_block tlt hmm h))
      fun h ↦ .inr fun hc ↦ (hx.colOff a hc).1 (hscr a h),
    StU.frame hx hrt hstu hsame fun a h ↦ ⟨(hoff a h).1, (hoff a h).2.1⟩,
    hx.segDone_add tlt hmm hstu.1 hseg hpost fun a h hc ↦ (hx.colOff a hc).1 (hscr a h), hdf⟩
  rcases h with h | h
  · exact .inr (.inr (.inl ⟨(g 25).toNat, htk.1, htk.2.1, hx.dst_block tlt hmm h⟩))
  · exact .inr (.inr (.inr (.inr h)))

end

end

end ProverAsm.Witness.X64.Tramp.Run
