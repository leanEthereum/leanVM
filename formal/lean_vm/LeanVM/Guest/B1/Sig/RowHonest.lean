/-
  LeanVM.Guest.B1.Sig.RowHonest

  The signature checks' rows hold at the honest words: a `wots_chain` step's, and a chain's.
-/

module

public import LeanVM.Guest.B1.Sig.WotsChain
import Mathlib.Tactic.FinCases
import LeanVM.Guest.Value.Bits

/-!
# Rows, honestly

The converse of `WotsChain`: a step of `wotsChain` whose value cells hold the value it reads (the
hinted start at the first step, the slot the step before wrote at the others) holds at that hinted
value when its output cells hold its output (`kout`): its slot's two cells, or at the last step the
stream's window (`chainRow_fits`). A chain whose slots hold its steps' outputs and whose stream window
holds its end, `kWalk` of its start, holds, its first row at the start (`wotsChain_honest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- The output state of one step over the 40-byte prefix `pre` from `x`. -/
def kout (pre x : List UInt8) : KeccakState := keccakF1600 (xorRate zeroState (padBlock (pre ++ x)))

theorem kstep_eq_kout (pre x : List UInt8) : kstep pre x = outputValue (kout pre x) := rfl

variable {X : Type} {rd : Reader} {ρ : X → E}

/-- **A `KECCAK` command holds** when it fits a hinted value and has its thirteen cells and its
output run's. -/
theorem keccak_sat {ins outs : List (Tm X)} {imm : ℕ} {f : KeccakFlags} (hi : ins.length = 13)
    (ho : outs.length = keccakOutCount f) {v : Vector UInt8 18} (h : CmdFits ρ (.keccak ins outs imm f) v) :
    Cmd.Sat rd ρ (.keccak ins outs imm f) :=
  ⟨by simpa using hi, by simpa using ho, v, h⟩

/-- A row without a flag that hints a value fits every hinted value once it fits one. -/
theorem cmdFits_of_free_eq_false {ins outs : List (Tm X)} {imm : ℕ} {f : KeccakFlags}
    (hf : f.free = false) {v : Vector UInt8 18} (h : CmdFits ρ (.keccak ins outs imm f) v)
    (w : Vector UInt8 18) : CmdFits ρ (.keccak ins outs imm f) w :=
  (keccakHolds_of_free_eq_false hf _ _ _ v w).mp h

/-! ## A range check -/

/-- The word at `g^i`, `0` where the memory has none: a range check's witness. -/
def memWord (rd : Reader) (i : ℕ) : E := (rd (addressOfIndex i)).getD 0

theorem loadHolds_memWord {i : ℕ} (h : (rd (addressOfIndex i)).isSome = true) :
    LoadHolds rd (ofK (addressOfIndex i)) 0 (memWord rd i) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp only [limb_ofK, memWord, hw, Option.getD_some]
  simpa [addressOfIndex] using hw

/-- **A range check of `g^a` under `g^n`**, `a ≤ n`, its witnesses read from a memory defined at
`g^a` and `g^(n - a)`. -/
theorem range_honest {x y t1 t2 k : Tm X} {a n : ℕ} (ha : a ≤ n)
    (h1 : (rd (addressOfIndex a)).isSome = true) (h2 : (rd (addressOfIndex (n - a))).isSome = true)
    (hx : x.eval ρ = ofK (addressOfIndex a)) (hy : y.eval ρ = ofK (addressOfIndex (n - a)))
    (ht1 : t1.eval ρ = memWord rd a) (ht2 : t2.eval ρ = memWord rd (n - a))
    (hk : k.eval ρ = ofK (addressOfIndex n)) : Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, ht1]; exact loadHolds_memWord h1
  · rw [hk, hx, hy, ← LeanVM.Guest.Value.gen_pow_eq_ofK, ← LeanVM.Guest.Value.gen_pow_eq_ofK,
    ← LeanVM.Guest.Value.gen_pow_eq_ofK, ← pow_add, Nat.add_sub_cancel' ha]
  · rw [hy, ht2]; exact loadHolds_memWord h2

/-! ## A row on its words

A row with no flag reading a value (`start`, `chain`, `enc`, `nodeL`, `nodeR`, `dig`) has an input
whatever its cells, once cell `0`'s low limb is zero; its output cells are then a function of its
words (`rowIn`). -/

/-- **A row's input**, `zeroState` where it has none. -/
def rowIn (f : KeccakFlags) (ins : List E) (imm : ℕ) (v : Vector UInt8 18) : KeccakState :=
  (keccakInput f (cellsOf f ins) (K.ofBits imm) v.toList).getD zeroState

theorem rowIn_eq {f : KeccakFlags} {ins : List E} {imm : ℕ} {v : Vector UInt8 18} {I : KeccakState}
    (h : keccakInput f (cellsOf f ins) (K.ofBits imm) v.toList = some I) : rowIn f ins imm v = I := by
  rw [rowIn, h, Option.getD_some]

/-- A row reading no value has an input once cell `0`'s low limb is zero. -/
theorem keccakInput_isSome {f : KeccakFlags} (hs : f.start = false) (hc : f.chain = false)
    (he : f.enc = false) (hl : f.nodeL = false) (hr : f.nodeR = false) (hd : f.dig = false)
    {cells : Fin 13 → E} (h0 : (cells 0).limb 0 = 0) (imm : K) (v : List UInt8) :
    (keccakInput f cells imm v).isSome = true := by
  rw [keccakInput_stages _ _ _ _ h0]
  unfold valueStage
  simp [hs, hc, he, hl, hr, hd]

/-- **A row writing its state** holds at its input once it has one, its outputs its output's cells. -/
theorem keccakHolds_st {f : KeccakFlags} (hst : f.st = true) {ins : List E} {imm : ℕ}
    {v : Vector UInt8 18} (h : (keccakInput f (cellsOf f ins) (K.ofBits imm) v.toList).isSome = true) :
    KeccakHolds f ins (List.ofFn (cellsOfState (keccakF1600 (rowIn f ins imm v)) f.outOdd)) imm v := by
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.mp h
  refine ⟨I, hI, ?_⟩
  unfold KeccakWrites
  rw [ite_eq_left hst, rowIn_eq hI]
  intro c
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

/-- **A row writing a truncated slot** holds at its input once it has one, its outputs its output's
first cell and truncated second. -/
theorem keccakHolds_slot {f : KeccakFlags} (hst : f.st = false) (hsw : f.sw = none) (htr : f.trunc = true)
    {ins : List E} {imm : ℕ} {v : Vector UInt8 18} {I : KeccakState}
    (h : keccakInput f (cellsOf f ins) (K.ofBits imm) v.toList = some I) :
    KeccakHolds f ins [firstOutputCell (keccakF1600 I), secondOutputCell true (keccakF1600 I)] imm v := by
  refine ⟨I, h, ?_⟩
  unfold KeccakWrites
  rw [ite_eq_right (by simp [hst]), hsw, htr]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## A chain's step -/

variable {c0 c1 cell : Tm X} {slot stream : ℕ → Tm X} {i d steps : ℕ} {pre : ℕ → List UInt8}

/-- **A chain's step, honestly**: with its value cells holding the value `x` it reads (the hinted
value at the first step, the slot the step before wrote at the others), and its output cells its
output, its slot's two cells or at the last step the stream's window, its row holds at `w`. -/
theorem chainRow_fits (hpre : ChainPre (c0.eval ρ) (c1.eval ρ) (cell.eval ρ) i steps pre) {j : ℕ}
    (hj : j < steps) {x : List UInt8} {w : Vector UInt8 18}
    (hin : if j = d then w.toList = x
      else SlotOf ((slot (2 * (j - d) - 2)).eval ρ) ((slot (2 * (j - d) - 1)).eval ρ) x)
    (hout : if j + 1 = steps then
        streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ((stream ((48 + 18 * i) / 16 - 3)).eval ρ)
          ((stream ((48 + 18 * i) / 16 - 3 + 1)).eval ρ) = kstep (pre j) x
      else (slot (2 * (j - d))).eval ρ = firstOutputCell (kout (pre j) x) ∧
        (slot (2 * (j - d) + 1)).eval ρ = secondOutputCell true (kout (pre j) x)) :
    CmdFits ρ (chainRow c0 c1 cell slot stream i d steps j) w := by
  obtain ⟨hodd, hkp, hsh, hdig, hst, hstart, hchain, henc, hw0, hw1, htr, hsw⟩ := chainFlags i d steps j
  set f := KeccakFlags.ofBits (chainBits i d steps j)
  show KeccakHolds f _ _ _ _
  refine ⟨xorRate zeroState (padBlock (pre j ++ x)), ?_, ?_⟩
  · by_cases hjd : j = d
    · rw [ite_eq_left hjd] at hin
      have hs : f.start = true := by rw [hstart, hjd, beq_self_eq_true]
      have hc : ∀ c, cellsOf f ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ)) c =
          if c.val = 3 then 0
          else cells13 ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ)) c := by
        intro c
        simp only [cellsOf, KeccakFlagBits.unread, hdig, hs, Bool.and_false, Bool.false_or,
          Bool.and_true]
        by_cases h3 : c.val = 3 <;> simp [h3]
      simp only [ite_eq_left hjd]
      have hp := hpre j hj f (cellsOf f ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ))) hkp hsh
        (by rw [hc, cells_chainIns]; rfl) (by rw [hc, cells_chainIns]; rfl)
        (by rw [hc, cells_chainIns]; rfl)
      have ht : OddTail (cellsOf f ((chainIns c0 c1 cell (kn 0) (kn 65536)).map (Tm.eval ρ))) 0
          (E.ofLimbs (K.ofBits (2 ^ 16)) 0) 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc9 => ?_⟩ <;> rw [hc, cells_chainIns] <;>
          first | rfl | (simp only [show c.val ≠ 3 ∧ c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val ≠ 2 ∧ c.val ≠ 4 ∧
            c.val ≠ 8 by omega, ite_false])
      rw [keccakInput_start hs hp ht (by simp), hin]
    · rw [ite_eq_right hjd] at hin
      have hs : f.chain = true := by rw [hchain]; simpa using hjd
      have hc : cellsOf f ((chainIns c0 c1 cell (slot (2 * (j - d) - 2)) (slot (2 * (j - d) - 1))).map
          (Tm.eval ρ)) = cells13 ((chainIns c0 c1 cell (slot (2 * (j - d) - 2))
            (slot (2 * (j - d) - 1))).map (Tm.eval ρ)) := by
        funext c
        have : f.start = false := by rw [hstart]; simpa using hjd
        simp [cellsOf, KeccakFlagBits.unread, hdig, this]
      simp only [ite_eq_right hjd]
      rw [hc]
      have hp := hpre j hj f (cells13 ((chainIns c0 c1 cell (slot (2 * (j - d) - 2))
          (slot (2 * (j - d) - 1))).map (Tm.eval ρ))) hkp hsh (by rw [cells_chainIns]; rfl)
        (by rw [cells_chainIns]; rfl) (by rw [cells_chainIns]; rfl)
      have ht : OddTail (cells13 ((chainIns c0 c1 cell (slot (2 * (j - d) - 2))
          (slot (2 * (j - d) - 1))).map (Tm.eval ρ))) ((slot (2 * (j - d) - 2)).eval ρ)
          ((slot (2 * (j - d) - 1)).eval ρ) 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc9 => ?_⟩ <;> rw [cells_chainIns] <;>
          first | rfl | (simp only [show c.val ≠ 3 ∧ c.val ≠ 0 ∧ c.val ≠ 1 ∧ c.val ≠ 2 ∧ c.val ≠ 4 ∧
            c.val ≠ 8 by omega, ite_false])
      exact keccakInput_chain hs hp hin ht _
  · unfold KeccakWrites
    rw [ite_eq_right (by simp [hst])]
    by_cases hl : j + 1 = steps
    · rw [ite_eq_left hl] at hout
      simp only [ite_eq_left hl]
      rw [hsw, ite_eq_left hl]
      exact hout
    · rw [ite_eq_right hl] at hout
      simp only [ite_eq_right hl]
      rw [hsw, ite_eq_right hl]
      have htr' : f.trunc = true := by rw [htr]; simpa using hl
      rw [htr']
      exact ⟨fun _ => hout.1, fun _ => hout.2⟩

/-! ## A chain -/

/-- A chain's rows have thirteen cells and two output cells. -/
theorem chainRow_sat (j : ℕ) {w : Vector UInt8 18}
    (h : CmdFits ρ (chainRow c0 c1 cell slot stream i d steps j) w) :
    Cmd.Sat rd ρ (chainRow c0 c1 cell slot stream i d steps j) := by
  obtain ⟨-, -, -, -, hst, -, -, -, -, hw1, -, -⟩ := chainFlags i d steps j
  unfold chainRow at h ⊢
  refine keccak_sat ?_ ?_ h
  · split <;> rfl
  · simp only [keccakOutCount, hst, hw1]
    split <;> rfl

/-- **A chain, honestly**: when chain `i`'s steps have the prefixes `pre j`, each step but the last
writes its output into its slot, and the stream's window holds the end, the steps' hashes of the
start `v` (`kWalk`), its commands hold, its first row at `v`. -/
theorem wotsChain_honest (hd : d < steps)
    (hpre : ChainPre (c0.eval ρ) (c1.eval ρ) (cell.eval ρ) i steps pre) {v : Vector UInt8 18}
    (hslot : ∀ k, d + k + 1 < steps →
      (slot (2 * k)).eval ρ = firstOutputCell (kout (pre (d + k)) (kWalk pre d k v.toList)) ∧
        (slot (2 * k + 1)).eval ρ = secondOutputCell true (kout (pre (d + k)) (kWalk pre d k v.toList)))
    (hend : streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ((stream ((48 + 18 * i) / 16 - 3)).eval ρ)
      ((stream ((48 + 18 * i) / 16 - 3 + 1)).eval ρ) = kWalk pre d (steps - d) v.toList) :
    Cmd.SatList rd ρ (wotsChain c0 c1 cell slot stream i d steps) ∧
      CmdFits ρ (chainRow c0 c1 cell slot stream i d steps d) v := by
  have row : ∀ k, d + k < steps → CmdFits ρ (chainRow c0 c1 cell slot stream i d steps (d + k)) v := by
    intro k hk
    refine chainRow_fits (x := kWalk pre d k v.toList) hpre hk ?_ ?_
    · rcases k with _ | k
      · rw [ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, show 2 * (k + 1) - 2 = 2 * k by omega,
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        obtain ⟨e0, e1⟩ := hslot k (by omega)
        rw [e0, e1, kWalk_succ, kstep_eq_kout]
        exact slotOf_output _
    · by_cases hl : d + k + 1 = steps
      · rw [ite_eq_left hl, ← kWalk_succ, show k + 1 = steps - d by omega]
        exact hend
      · rw [ite_eq_right hl, Nat.add_sub_cancel_left]
        exact hslot k (by omega)
  refine ⟨?_, by simpa using row 0 hd⟩
  rw [wotsChain_eq, satList_map]
  intro j hj
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact chainRow_sat _ (row k (by omega))

end
end LeanVM.Guest.B1.Sig
