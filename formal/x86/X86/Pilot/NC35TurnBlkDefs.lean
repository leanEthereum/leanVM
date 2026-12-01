module

public import X86.Pilot.NC35TurnKit

/-!
# `Terms::project`'s pool task (`New_call_35`): `sequences.block`'s cuts

The rows `sequences.block` reads (`lP`, `sP`, `fP` and their lengths, as `whir_lanes::row` returns them), `blk` per
`Sequences` variant (`blk_l`, `blk_s`, `blk_f`), what every point of the block keeps (`KB`, carried through a change of
the stack below the saves by `kb_stk`), and a change's frame windows (`SX`).
-/

namespace X86.Pilot.NC35TurnBlkDefs

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit

@[expose] public section

/-! ## The rows -/

section
variable [XHostV]

/-- The sequence's quotient and remainder by `s`. -/
def qd (m : MachineData) (t : Nat) : Nat := seqOf m t / (sW m).toNat
def qr (m : MachineData) (t : Nat) : Nat := seqOf m t % (sW m).toNat

/-- `Lanes`: the row `2 m + j`, as `whir_lanes::row` returns it. -/
def lL (m : MachineData) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * qd m t + qr m t)
def lP (m : MachineData) (t : Nat) : BitVec 64 :=
  if rowBad (lL m t) (sqA m 8) (sqA m 24) then 8 else sqA m 16 + lL m t * sqA m 8 * 8
def lN (m : MachineData) (t : Nat) : BitVec 64 := if rowBad (lL m t) (sqA m 8) (sqA m 24) then 0 else sqA m 8

/-- `StackXf`: the row `2 m`. -/
def sl (m : MachineData) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * qd m t)
def sP (m : MachineData) (t : Nat) : BitVec 64 :=
  if rowBad (sl m t) (sqA m 8) (sqA m 24) then 8 else sqA m 16 + sl m t * sqA m 8 * 8
def sN (m : MachineData) (t : Nat) : BitVec 64 := if rowBad (sl m t) (sqA m 8) (sqA m 24) then 0 else sqA m 8

/-- `FoldedXf`: the lane `2 m` of `coefs` with `stride`. -/
def fP (m : MachineData) (t : Nat) : BitVec 64 :=
  if rowBad (sl m t) (ew m (fdP m) 32) (ew m (fdP m) 16) then 8
  else ew m (fdP m) 8 + (sl m t * ew m (fdP m) 32) <<< 4
def fN (m : MachineData) (t : Nat) : BitVec 64 :=
  if rowBad (sl m t) (ew m (fdP m) 32) (ew m (fdP m) 16) then 0 else ew m (fdP m) 32

theorem blk_l {m : MachineData} {t h x : Nat} (h0 : sqT m = 0) :
    blk m t h x = if 64 * h + 63 < (lN m t).toNat ∧ lP m t ≠ 0 then
      word m.dmem (lP m t + BitVec.ofNat 64 (8 * (64 * h + x))) else 0 := by
  unfold blk lN lP lL qd qr
  simp only [h0, ↓reduceIte]
  cases rowBad (BitVec.ofNat 64 (2 * (seqOf m t / (sW m).toNat) + seqOf m t % (sW m).toNat)) (sqA m 8) (sqA m 24)
  · rfl
  · simp only [↓reduceIte]
    rfl

theorem blk_s {m : MachineData} {t h x : Nat} (h1 : sqT m = 1) :
    blk m t h x = XmulXAt.xAt m.dmem (sP m t) (sN m t).toNat XmulXAt.T (BitVec.ofNat 64 (64 * h + x)) := by
  unfold blk sN sP sl qd
  simp only [h1, show ¬(1 : BitVec 64) = 0 by decide, ↓reduceIte]
  cases rowBad (BitVec.ofNat 64 (2 * (seqOf m t / (sW m).toNat))) (sqA m 8) (sqA m 24) <;> rfl

theorem blk_f {m : MachineData} {t h x : Nat} (h2 : sqT m = 2) :
    blk m t h x = if qr m t = 0 then
      (XmulXAtF128.xAt2 m.dmem (fP m t) (fN m t).toNat XmulXAt.T (BitVec.ofNat 64 (64 * h + x))).1 else
      (XmulXAtF128.xAt2 m.dmem (fP m t) (fN m t).toNat XmulXAt.T (BitVec.ofNat 64 (64 * h + x))).2 := by
  unfold blk fN fP sl qd qr
  simp only [h2, show ¬(2 : BitVec 64) = 0 by decide, show ¬(2 : BitVec 64) = 1 by decide, ↓reduceIte]
  cases rowBad (BitVec.ofNat 64 (2 * (seqOf m t / (sW m).toNat))) (ew m (fdP m) 32) (ew m (fdP m) 16) <;> rfl

end

/-! ## Frame windows -/

section
variable [AllocModel]

/-- A change in the stack below the saves, outside the frame or inside frame windows `lim`. -/
def SX (m : MachineData) (lim : List (Nat × Nat)) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∧
    ((∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨
      (G m).toNat + 5888 ≤ q.toNat)

theorem SX.or {m : MachineData} {lim : List (Nat × Nat)} {X Y : BitVec 64 → Prop} (hX : SX m lim X)
    (hY : SX m lim Y) : SX m lim fun q => X q ∨ Y q := fun q h => h.elim (hX q) (hY q)

theorem SX.mono {m : MachineData} {lim lim' : List (Nat × Nat)} {X : BitVec 64 → Prop} (hX : SX m lim X)
    (h : ∀ w ∈ lim, ∃ w' ∈ lim', w'.1 ≤ w.1 ∧ w.2 ≤ w'.2) : SX m lim' X := fun q hq => by
  refine ⟨(hX q hq).1, ?_⟩
  rcases (hX q hq).2 with ⟨w, hw, a, b⟩ | a | a
  · obtain ⟨w', hw', c, d⟩ := h w hw
    exact .inl ⟨w', hw', by omega_only [a, c], by omega_only [b, d]⟩
  · exact .inr (.inl a)
  · exact .inr (.inr a)

/-- Region-0 ranges (offsets from `F`) as frame windows (offsets from `G`). -/
def shiftL (lim : List (Nat × Nat × Nat)) : List (Nat × Nat) := lim.map fun p => (p.2.1 - 32, p.2.2 - 32)

/-- The ranges a walk writes in region 0 (`frR`), each below the frame or inside it. -/
def frOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 5920) && (decide (p.2.2 ≤ 32) || decide (32 ≤ p.2.1))

/-- **A walk's frame in region 0** as frame windows. -/
theorem sx_fr {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hl : frOk lim = true) :
    SX m (shiftL lim) (fun q => ∃ p ∈ lim, (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  intro q ⟨p, hp, a, b⟩
  have hp' := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp'
  refine ⟨⟨by omega_only [a, f1], by omega_only [b, hp', f2]⟩, ?_⟩
  rcases hp'.2 with c | c
  · exact .inr (.inl (by omega_only [b, c, f0, g3]))
  · exact .inl ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, by omega_only [a, c, f0, g3], by omega_only [b, c, f0, g3]⟩

/-- A frame word outside a change's windows. -/
theorem fwd_sx {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {lim : List (Nat × Nat)} (hX : SX m lim X) {o : Nat} (hl : lim.all (fun w => decide (w.2 ≤ o) ||
      decide (o + 8 ≤ w.1)) = true) (ho : o + 8 ≤ 5888) : fwd m d' o = fwd m d o := by
  refine fwd_win hpre hf (fun q h => (hX q h).2) (lo := o) (hi := o + 8) (fun w hw => ?_) ho (Nat.le_refl _)
    (Nat.le_refl _)
  have := List.all_eq_true.mp hl w hw
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact this

/-- A change's windows miss the words `KB` keeps but the byte at 256: the constants', the table's, 168, `last` (592
to 1112). -/
def kbOk (lim : List (Nat × Nat)) : Bool :=
  winOk lim && lim.all fun w => (decide (w.2 ≤ 168) || decide (176 ≤ w.1)) &&
    (decide (w.2 ≤ 592) || decide (1112 ≤ w.1))

/-- A change's windows miss the byte at 256. -/
def n256 (lim : List (Nat × Nat)) : Bool := lim.all fun w => decide (w.2 ≤ 256) || decide (264 ≤ w.1)

end

/-! ## What every point keeps -/

section
variable [XHostV] [AllocModel]

/-- **What every point of the block keeps**: `Tk`, frame 168 and the byte at 256 whether a block was fed, the head's
state and `last`. -/
structure KB (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  tk : Tk m t h d0 A st
  w168 : fwd m st.data.dmem 168 = BitVec.ofNat 64 (if bS m t < h then 1 else 0)
  w256 : BinOp.apply .and .W8 (wordN st.data.dmem (G m + BitVec.ofNat 64 256) 1) (BitVec.ofNat 64 1) =
    if bS m t < h then 1 else 0
  ps : PsMem m t st.data.dmem A (st0 m t h)
  last : ∀ l, (st0 m t h).last = some l → ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = l x

/-- **`KB` through a change** of the stack below the saves, from `Tk`, 168, the state and `last` before it, the byte
at 256 after it. -/
theorem kb_gen {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hT : Tk m t h d0 A st) (h168 : fwd m st.data.dmem 168 = BitVec.ofNat 64 (if bS m t < h then 1 else 0))
    (hps : PsMem m t st.data.dmem A (st0 m t h))
    (hla : ∀ l, (st0 m t h).last = some l → ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = l x)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : SX m lim X) (hd : kbOk lim = true) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544)
    (h12 : st'.data.regs.get64 .r12 = BitVec.ofNat 64 h)
    (h256 : BinOp.apply .and .W8 (wordN st'.data.dmem (G m + BitVec.ofNat 64 256) 1) (BitVec.ofNat 64 1) =
      if bS m t < h then 1 else 0) : KB m t h d0 A st' := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold kbOk at hd
  rw [Bool.and_eq_true] at hd
  obtain ⟨hwo, hd⟩ := hd
  have hl : ∀ w ∈ lim, (w.2 ≤ 168 ∨ 176 ≤ w.1) ∧ (w.2 ≤ 592 ∨ 1112 ≤ w.1) := fun w hw => by
    have := List.all_eq_true.mp hd w hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  have out : ∀ lo hi, (∀ w ∈ lim, w.2 ≤ lo ∨ hi ≤ w.1) → hi ≤ 5888 → ∀ q, X q →
      q.toNat < (G m).toNat + lo ∨ (G m).toNat + hi ≤ q.toNat := fun lo hi hw hhi q hq => by
    rcases (hX q hq).2 with ⟨w, hwl, a, b⟩ | a | a
    · rcases hw w hwl with c | c
      · exact .inl (by omega_only [b, c])
      · exact .inr (by omega_only [a, c])
    · exact .inl (by omega_only [a])
    · exact .inr (by omega_only [a, hhi])
  have hX1 := fun q h => (hX q h).1
  have hw := fun q h => (hX q h).2
  refine ⟨tk_stk hpre hT hf hX1 lim hw hwo hk hdf hsp hbp h15 h12
    (out 592 600 (fun w hw' => by have := (hl w hw').2; omega_only [this]) (by decide)), ?_, h256,
    ps_stk hpre hT.bd.k0 hT.bd.heap hf hX1 hps, fun l hl' x hx => ?_⟩
  · rw [fwd_keep hpre hf (lo := 168) (hi := 176) (by decide)
      (out 168 176 (fun w hw' => (hl w hw').1) (by decide)) (Nat.le_refl _) (Nat.le_refl _)]
    exact h168
  · rw [fwd_keep hpre hf (lo := 592) (hi := 1112) (by decide)
      (out 592 1112 (fun w hw' => (hl w hw').2) (by decide)) (by omega_only []) (by omega_only [hx])]
    exact hla l hl' x hx

/-- **`KB` through a change** of the stack below the saves. -/
theorem kb_stk {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hK : KB m t h d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    {lim : List (Nat × Nat)} (hX : SX m lim X) (hd : kbOk lim = true) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544)
    (h12 : st'.data.regs.get64 .r12 = BitVec.ofNat 64 h) (h2 : n256 lim = true) : KB m t h d0 A st' := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  refine kb_gen hpre hK.tk hK.w168 hK.ps hK.last hf hX hd hk hdf hsp hbp h15 h12 ?_
  rw [hf.wordN fun i hi hx => ?_]
  · exact hK.w256
  have e : (G m + BitVec.ofNat 64 256 + BitVec.ofNat 64 i).toNat = (G m).toNat + 256 + i := by
    rw [add_off, toNat_add_ofNat _ _ (by omega_only [hi, g4, g0, g1, g5])]; omega_only []
  rcases (hX _ hx).2 with ⟨w, hwl, a, b⟩ | a | a
  · have := List.all_eq_true.mp h2 w hwl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rw [e] at a b
    omega_only [a, b, this, hi]
  · rw [e] at a; omega_only [a]
  · rw [e] at a; omega_only [a, hi]

end

end

end X86.Pilot.NC35TurnBlkDefs
