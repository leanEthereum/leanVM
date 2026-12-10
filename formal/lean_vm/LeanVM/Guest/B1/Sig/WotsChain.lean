/-
  LeanVM.Guest.B1.Sig.WotsChain

  `wots_chain`'s commands are sound: a chain's end is its steps' hashes of its start.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.B1.Sig.KRow
import Mathlib.Tactic.FinCases

/-!
# A chain, sound

Each step of `wotsChain` is a fresh odd row over `P ‖ ADRSc ‖ value` (`KRow`): its prefix `pre j`
(`ChainPre`, the scheme's), and its value the hinted start at the first step (`keccakInput_start`),
the slot the step before wrote at the others (`keccakInput_chain`). So a step's output value is
`kstep (pre j)` of its input value, a step but the last writes it into its slot (`SlotOf`), and the
last writes it into the stream's window (`wotsChain_sound`): the end is `kWalk`, the steps' hashes
of the start.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The steps -/

/-- One step over the 40-byte prefix `pre`: the output value of the padded block `pre ‖ x`. -/
def kstep (pre x : List UInt8) : List UInt8 :=
  outputValue (keccakF1600 (xorRate zeroState (padBlock (pre ++ x))))

/-- `n` steps from step `j`, over the prefixes `pre j`, `pre (j + 1)`, …. -/
def kWalk (pre : ℕ → List UInt8) : ℕ → ℕ → List UInt8 → List UInt8
  | _, 0, x => x
  | j, n + 1, x => kWalk pre (j + 1) n (kstep (pre j) x)

theorem kWalk_succ (pre : ℕ → List UInt8) : ∀ (j n : ℕ) (x : List UInt8),
    kWalk pre j (n + 1) x = kstep (pre (j + n)) (kWalk pre j n x)
  | _, 0, _ => rfl
  | j, n + 1, x => by
    rw [kWalk, kWalk_succ pre (j + 1) n, kWalk, show j + 1 + n = j + (n + 1) by omega]

/-- **The prefixes of chain `i`'s `n` steps**: a row under `kp` with no shift whose cells `0`, `1`,
`2` are `w0`, `w1`, `w2` and whose immediate is step `j < n`'s has the prefix `pre j`. -/
def ChainPre (w0 w1 w2 : E) (i n : ℕ) (pre : ℕ → List UInt8) : Prop :=
  ∀ j < n, ∀ (f : KeccakFlags) (cells : Fin 13 → E), f.kp = true → f.shift = none →
    cells 0 = w0 → cells 1 = w1 → cells 2 = w2 → RowPrefix f cells (K.ofBits (chainImm i j)) (pre j)

/-! ## A step's row -/

variable {X : Type} {rd : Reader} {ρ : X → E} {c0 c1 cell : Tm X} {slot stream : ℕ → Tm X}
  {i d steps : ℕ} {pre : ℕ → List UInt8}

/-- Step `j`'s flags (`wotsChain`'s). -/
def chainBits (i d steps j : ℕ) : KeccakFlagBits :=
  { odd := true, w0 := true, w1 := true, kp := true, start := j == d, chain := j != d,
    trunc := j + 1 != steps,
    sw := if j + 1 = steps then some ⟨i % 8, Nat.mod_lt _ (by decide)⟩ else none }

/-- Step `j`'s row (`wotsChain`'s). -/
def chainRow (c0 c1 cell : Tm X) (slot stream : ℕ → Tm X) (i d steps j : ℕ) : Cmd X :=
  let m := (48 + 18 * i) / 16 - 3
  let u := 2 * (j - d)
  let ins := if j = d then chainIns c0 c1 cell (kn 0) (kn 65536)
    else chainIns c0 c1 cell (slot (u - 2)) (slot (u - 1))
  let outs := if j + 1 = steps then [stream m, stream (m + 1)] else [slot u, slot (u + 1)]
  .keccak ins outs (chainImm i j) (.ofBits (chainBits i d steps j))

theorem wotsChain_eq (c0 c1 cell : Tm X) (slot stream : ℕ → Tm X) (i d steps : ℕ) :
    wotsChain c0 c1 cell slot stream i d steps =
      (List.range' d (steps - d)).map (chainRow c0 c1 cell slot stream i d steps) := rfl

/-- A chain's first command is its first step's row. -/
theorem wotsChain_head (hd : d < steps) (c : Cmd X) :
    (wotsChain c0 c1 cell slot stream i d steps).headD c = chainRow c0 c1 cell slot stream i d steps d := by
  rw [wotsChain_eq, show steps - d = (steps - d - 1) + 1 by omega, List.range'_succ]
  rfl

theorem ofBits_bits {b : KeccakFlagBits} (h : b.valid = true) : (KeccakFlags.ofBits b).toKeccakFlagBits = b := by
  simp [KeccakFlags.ofBits, h]

theorem chainBits_valid (i d steps j : ℕ) : (chainBits i d steps j).valid = true := by
  unfold chainBits
  cases e1 : (j == d) <;> by_cases h2 : j + 1 = steps <;>
    simp [KeccakFlagBits.valid, e1, h2, bne]

/-- A step's flags, read. -/
theorem chainFlags (i d steps j : ℕ) :
    let f := KeccakFlags.ofBits (chainBits i d steps j)
    f.odd = true ∧ f.kp = true ∧ f.shift = none ∧ f.dig = false ∧ f.st = false ∧
      f.start = (j == d) ∧ f.chain = (j != d) ∧ f.enc = false ∧ f.w0 = true ∧ f.w1 = true ∧
      f.trunc = (j + 1 != steps) ∧
      f.sw = if j + 1 = steps then some ⟨i % 8, Nat.mod_lt _ (by decide)⟩ else none := by
  have e := ofBits_bits (chainBits_valid i d steps j)
  have hf : ∀ {α : Type} (get : KeccakFlagBits → α),
      get (KeccakFlags.ofBits (chainBits i d steps j)).toKeccakFlagBits = get (chainBits i d steps j) :=
    fun get => by rw [e]
  refine ⟨hf (·.odd), hf (·.kp), hf (·.shift), hf (·.dig), hf (·.st), hf (·.start), hf (·.chain),
    hf (·.enc), hf (·.w0), hf (·.w1), hf (·.trunc), hf (·.sw)⟩

/-- A step's cells: the QP cells, the address cell, the value's two, the tail of a chain step. -/
theorem cells_chainIns (a b : Tm X) (c : Fin 13) :
    cells13 ((chainIns c0 c1 cell a b).map (Tm.eval ρ)) c =
      if c.val = 0 then c0.eval ρ else if c.val = 1 then c1.eval ρ else if c.val = 2 then cell.eval ρ
      else if c.val = 3 then a.eval ρ else if c.val = 4 then b.eval ρ
      else if c.val = 8 then word 0 (2 ^ 63) else 0 := by
  fin_cases c <;> rfl

/-- **A step's row, sound**: with the value `x` it reads (the hinted value at the first step, the
slot the step before wrote at the others), its output value is `kstep (pre j) x`, written into its
slot, or at the last step into the stream's window. -/
theorem chainRow_out (hpre : ChainPre (c0.eval ρ) (c1.eval ρ) (cell.eval ρ) i steps pre) {j : ℕ}
    (hj : j < steps)
    {x : List UInt8} {w : Vector UInt8 18}
    (hin : if j = d then w.toList = x
      else SlotOf ((slot (2 * (j - d) - 2)).eval ρ) ((slot (2 * (j - d) - 1)).eval ρ) x)
    (h : CmdFits ρ (chainRow c0 c1 cell slot stream i d steps j) w) :
    if j + 1 = steps then
      streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ((stream ((48 + 18 * i) / 16 - 3)).eval ρ)
        ((stream ((48 + 18 * i) / 16 - 3 + 1)).eval ρ) = kstep (pre j) x
    else SlotOf ((slot (2 * (j - d))).eval ρ) ((slot (2 * (j - d) + 1)).eval ρ) (kstep (pre j) x) := by
  obtain ⟨hodd, hkp, hsh, hdig, hst, hstart, hchain, henc, hw0, hw1, htr, hsw⟩ := chainFlags i d steps j
  obtain ⟨input, hinput, hwr⟩ := h
  set f := KeccakFlags.ofBits (chainBits i d steps j)
  -- the input
  have hI : input = xorRate zeroState (padBlock (pre j ++ x)) := by
    by_cases hjd : j = d
    · rw [ite_eq_left hjd] at hin
      have hs : f.start = true := by rw [hstart, hjd, beq_self_eq_true]
      have hc : ∀ c, cellsOf f ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ)) c =
          if c.val = 3 then 0
          else cells13 ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ)) c := by
        intro c
        simp only [cellsOf, KeccakFlagBits.unread, hdig, hs, Bool.and_false, Bool.false_or,
          Bool.and_true]
        by_cases h3 : c.val = 3 <;> simp [h3]
      simp only [ite_eq_left hjd] at hinput
      have hp := hpre j hj f (cellsOf f ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ))) hkp hsh
        (by rw [hc, cells_chainIns]; rfl) (by rw [hc, cells_chainIns]; rfl)
        (by rw [hc, cells_chainIns]; rfl)
      have ht : OddTail (cellsOf f ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ))) 0
          (E.ofLimbs (K.ofBits (2 ^ 16)) 0) 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc9 => ?_⟩ <;> rw [hc, cells_chainIns] <;>
          first | rfl | (simp only [show c.val ≠ 3 ∧ c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val ≠ 2 ∧ c.val ≠ 4 ∧
            c.val ≠ 8 by omega, ite_false])
      rw [keccakInput_start hs hp ht (by simp), hin] at hinput
      exact (Option.some.inj hinput).symm
    · rw [ite_eq_right hjd] at hin
      have hs : f.chain = true := by rw [hchain]; simpa using hjd
      have hc : cellsOf f ((chainIns c0 c1 cell (slot (2 * (j - d) - 2)) (slot (2 * (j - d) - 1))).map
          (Tm.eval ρ)) = cells13 ((chainIns c0 c1 cell (slot (2 * (j - d) - 2))
            (slot (2 * (j - d) - 1))).map (Tm.eval ρ)) := by
        funext c
        have : f.start = false := by rw [hstart]; simpa using hjd
        simp [cellsOf, KeccakFlagBits.unread, hdig, this]
      simp only [ite_eq_right hjd] at hinput
      rw [hc] at hinput
      have hp := hpre j hj f (cells13 ((chainIns c0 c1 cell (slot (2 * (j - d) - 2))
          (slot (2 * (j - d) - 1))).map (Tm.eval ρ))) hkp hsh (by rw [cells_chainIns]; rfl) (by rw [cells_chainIns]; rfl)
        (by rw [cells_chainIns]; rfl)
      have ht : OddTail (cells13 ((chainIns c0 c1 cell (slot (2 * (j - d) - 2))
          (slot (2 * (j - d) - 1))).map (Tm.eval ρ))) ((slot (2 * (j - d) - 2)).eval ρ)
          ((slot (2 * (j - d) - 1)).eval ρ) 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc9 => ?_⟩ <;> rw [cells_chainIns] <;>
          first | rfl | (simp only [show c.val ≠ 3 ∧ c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val ≠ 2 ∧ c.val ≠ 4 ∧
            c.val ≠ 8 by omega, ite_false])
      rw [keccakInput_chain hs hp hin ht] at hinput
      exact (Option.some.inj hinput).symm
  subst hI
  -- the output
  unfold KeccakWrites at hwr
  rw [ite_eq_right (by simp [hst])] at hwr
  by_cases hl : j + 1 = steps
  · rw [ite_eq_left hl]
    simp only [ite_eq_left hl] at hwr
    rw [hsw, ite_eq_left hl] at hwr
    exact hwr
  · rw [ite_eq_right hl]
    simp only [ite_eq_right hl] at hwr
    rw [hsw, ite_eq_right hl] at hwr
    have htr' : f.trunc = true := by rw [htr]; simpa using hl
    obtain ⟨e0, e1⟩ := hwr
    have a0 := e0 hw0
    have a1 := e1 hw1
    rw [htr'] at a1
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at a0 a1
    rw [a0, a1]
    exact slotOf_output _

/-! ## A chain -/

/-- Every command of a mapped list holds. -/
theorem satList_map {α : Type} {F : α → Cmd X} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map F) ↔ ∀ a ∈ l, (F a).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | a :: l => by
    rw [List.map_cons, Cmd.satList_cons, satList_map]
    simp

/-- **A chain, sound**: when chain `i`'s steps have the prefixes `pre j` and its first row holds
with the start `v`, its end, in the stream's window, is the steps' hashes of `v` (`kWalk`). -/
theorem wotsChain_sound (hd : d < steps) (hpre : ChainPre (c0.eval ρ) (c1.eval ρ) (cell.eval ρ) i steps pre)
    (hs : Cmd.SatList rd ρ (wotsChain c0 c1 cell slot stream i d steps)) {v : Vector UInt8 18}
    (hfit : CmdFits ρ (chainRow c0 c1 cell slot stream i d steps d) v) :
    streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ((stream ((48 + 18 * i) / 16 - 3)).eval ρ)
      ((stream ((48 + 18 * i) / 16 - 3 + 1)).eval ρ) = kWalk pre d (steps - d) v.toList := by
  rw [wotsChain_eq, satList_map] at hs
  have hrow : ∀ k, d + k < steps → ∃ w : Vector UInt8 18,
      CmdFits ρ (chainRow c0 c1 cell slot stream i d steps (d + k)) w := by
    intro k hk
    have h := hs (d + k) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    obtain ⟨-, -, w, hw⟩ := h
    exact ⟨w, hw⟩
  have step : ∀ k, d + k < steps →
      if d + k + 1 = steps then
        streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ((stream ((48 + 18 * i) / 16 - 3)).eval ρ)
          ((stream ((48 + 18 * i) / 16 - 3 + 1)).eval ρ) = kWalk pre d (k + 1) v.toList
      else SlotOf ((slot (2 * k)).eval ρ) ((slot (2 * k + 1)).eval ρ) (kWalk pre d (k + 1) v.toList) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h := chainRow_out (x := v.toList) (j := d) hpre hd (by rw [ite_eq_left rfl]) hfit
      simpa [Nat.sub_self, kWalk] using h
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rw [ite_eq_right (by omega)] at hprev
      obtain ⟨w, hw⟩ := hrow (k + 1) hk
      have hin : if d + (k + 1) = d then w.toList = kWalk pre d (k + 1) v.toList
          else SlotOf ((slot (2 * (d + (k + 1) - d) - 2)).eval ρ)
            ((slot (2 * (d + (k + 1) - d) - 1)).eval ρ) (kWalk pre d (k + 1) v.toList) := by
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, show 2 * (k + 1) - 2 = 2 * k by omega,
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        exact hprev
      have h := chainRow_out hpre hk hin hw
      rw [Nat.add_sub_cancel_left, ← kWalk_succ] at h
      exact h
  have h := step (steps - d - 1) (by omega)
  rw [ite_eq_left (by omega), show steps - d - 1 + 1 = steps - d by omega] at h
  exact h

end
end LeanVM.Guest.B1.Sig
