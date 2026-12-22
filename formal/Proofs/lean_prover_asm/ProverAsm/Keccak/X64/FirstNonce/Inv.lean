module

public import ProverAsm.Keccak.X64.FirstNonce.Values
public import ProverAsm.Model.Keccak.Contract

/-!
# `first_nonce`'s loop invariant

From the entry's state `m0`: the template `tplOf`, lane `posOf`, the range's ends `startOf`,
`stopOf`, the mask `maskOf`, and the search's model from a batch's first nonce (`res`, the Rust's
loop `firstNonceLoop` over four states, which `firstNonce_eq_firstPassing` makes the contract's
`firstPassing` from the start). Every cut after the prologue keeps `Base`: memory as at the entry
outside the stack, the direction flag clear, the frame where the prologue put it, the tables
32-aligned, the template's lanes, the batch's first nonce below the stop with the same answer as the
start, R9 lane `at`'s slot. The cut after `j` steps of a batch (`node p j`) adds its own facts
(`fact`): after a round, the four states' lanes the rounds of the batch's states (`RoundF`); at the
test, the tested lanes and the count (`TestF`).
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Model.Keccak.Sponge ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64.Scalar (afterRounds)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

section
variable [Kraken.Labels]

/-- The template: the 200 bytes at the entry's RDI. -/
def tplOf (m0 : MachineData) : KeccakState := lanesOf (bytesOf m0.dmem (reg m0 .rdi) 200)
/-- The lane the nonce goes into: RSI. -/
def posOf (m0 : MachineData) : Nat := (reg m0 .rsi).toNat
/-- The range's start: RDX. -/
def startOf (m0 : MachineData) : UInt64 := UInt64.ofBitVec (reg m0 .rdx)
/-- The range's stop: RCX. -/
def stopOf (m0 : MachineData) : UInt64 := UInt64.ofBitVec (reg m0 .rcx)
/-- The mask: R8. -/
def maskOf (m0 : MachineData) : UInt64 := UInt64.ofBitVec (reg m0 .r8)

/-- The search from a batch's first nonce `f`: `first_nonce_with`'s loop on four states. -/
def res (m0 : MachineData) (f : UInt64) : Option UInt64 :=
  firstNonceLoop (w := 4) (by decide) (splatAll (tplOf m0)) (posOf m0) (stopOf m0) 3 (maskOf m0) f

/-- The aligned frame's base: 24 bytes below the entry's RSP, aligned down to 32, less 2624. -/
def alignedBase (m0 : MachineData) : BitVec 64 :=
  ((rspOf m0 - BitVec.ofNat 64 24) &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2624

/-- Memory is the entry's outside the stack. -/
def StackFrame (m0 d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (InRange (stackOf m0 firstNonceStack) firstNonceStack)

/-- The batch's first nonce. -/
def firstOf (g : Nat → BitVec 64) : UInt64 := UInt64.ofBitVec (g firstG)

/-- **What every cut after the prologue keeps.** -/
structure Base (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  frame : StackFrame m0 d
  df : d.df = false
  base : g 23 = alignedBase m0
  al : ∀ r ∈ [19, 20, 21, 23], (g r).toNat % 32 = 0
  tpl : ∀ i (h : i < 25), g (tG i) = (tplOf m0)[i].toBitVec
  lt : firstOf g < stopOf m0
  res : res m0 (startOf m0) = res m0 (firstOf g)
  r9 : g r9G = g 23 + BitVec.ofNat 64 (896 + 32 * posOf m0)
  pos : posOf m0 < 25

/-- The batch's state `l`. -/
def stOf (m0 : MachineData) (g : Nat → BitVec 64) (l : Nat) : KeccakState :=
  inS (tplOf m0) (posOf m0) (firstOf g) l

/-- After `r` rounds: each state's lanes the rounds of the batch's state, the parities theirs when
`par`. -/
def RoundF (m0 : MachineData) (r : Nat) (par : Bool) (g : Nat → BitVec 64) : Prop :=
  ∀ l < 4, lanes4 g l = afterRounds (stOf m0 g l) r ∧ (par = true → pars4 g l = parities u64Ops (lanes4 g l))

/-- The batch's lane count: `min(stop - first, 4)`. -/
def nT (m0 : MachineData) (g : Nat → BitVec 64) : Nat := (min (stopOf m0 - firstOf g) 4).toNat

/-- The tested lane of state `l` of the batch from `f`: lane 3 of its `keccakF1600`. -/
def tested (m0 : MachineData) (f : UInt64) (l : Nat) : UInt64 :=
  Keccak.lane (keccakF1600 (inS (tplOf m0) (posOf m0) f l)) 3

/-- At the test's lane `t`: lanes left, the count, the tested lanes, the lanes before `t`
failed. -/
def TestF (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) : Prop :=
  t < nT m0 g ∧ g rdiG = BitVec.ofNat 64 (8 * (nT m0 g - t)) ∧
    (∀ l < 4, g (testG l) = (tested m0 (firstOf g) l).toBitVec) ∧
    ∀ l < t, tested m0 (firstOf g) l &&& maskOf m0 ≠ 0

/-- The batch's cuts: its head (0), the rounds' heads and mids (1 to 22), their end (23), the test
(24 to 27). -/
def node (p j : Nat) : Cut2 :=
  if j = 0 then batch p else if j ≤ 22 then (if j % 2 = 1 then head (j / 2) else mid (j / 2 - 1))
  else if j = 23 then post else test (j - 24)

/-- The facts at `node p j`. -/
def fact (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base m0 g d ∧ (1 ≤ j → j ≤ 23 → RoundF m0 (j - 1) (decide (j % 2 = 1)) g) ∧
    (24 ≤ j → TestF m0 (j - 24) g)

/-- The measure: the nonces left, then the steps left in the batch. -/
def μ (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  (stopOf m0 - firstOf g).toNat * 32 + (31 - j)

/-- The contract's answer in RAX and RDX. -/
def Answer (m0 m : MachineData) : Prop :=
  match firstPassing (lanesOf (bytesOf m0.dmem (reg m0 .rdi) 200)) (reg m0 .rsi).toNat
      (UInt64.ofBitVec (reg m0 .rdx)) (UInt64.ofBitVec (reg m0 .rcx)) (UInt64.ofBitVec (reg m0 .r8)) with
  | none => reg m .rax = 0
  | some nonce => reg m .rax = 1 ∧ reg m .rdx = nonce.toBitVec

end

end

/-! ## The model -/

public section

variable {m0 : MachineData}

/-- The contract's answer is the search's from the start. -/
theorem firstPassing_eq (hpos : posOf m0 < 25) :
    firstPassing (lanesOf (bytesOf m0.dmem (reg m0 .rdi) 200)) (reg m0 .rsi).toNat
      (UInt64.ofBitVec (reg m0 .rdx)) (UInt64.ofBitVec (reg m0 .rcx)) (UInt64.ofBitVec (reg m0 .r8)) =
    res m0 (startOf m0) :=
  (Contract.firstNonce_eq_firstPassing (tplOf m0) hpos _ _ _).symm

/-- A batch from `f < stop`: its first passing lane among the first `nT`, else the next batch. -/
theorem res_batch {f : UInt64} (hf : f < stopOf m0) :
    res m0 f = match ((nonceBatch (splatAll (w := 4) (tplOf m0)) (posOf m0) 3 f).take
        (min (stopOf m0 - f) (4 : Nat).toUInt64).toNat).findIdx? (fun x ↦ x &&& maskOf m0 == 0) with
      | some l => some (f + l.toUInt64)
      | none => res m0 (saturatingAdd f 4) := by
  rw [res, firstNonceLoop]
  simp only [hf, ↓reduceDIte]
  rfl

/-- Past the stop, none. -/
theorem res_stop {f : UInt64} (hf : ¬f < stopOf m0) : res m0 f = none := by
  rw [res, firstNonceLoop]
  simp only [hf, ↓reduceDIte]

/-- Lane `l` of a batch is lane 3 of `keccakF1600` of state `l`. -/
theorem nonceBatch_lane (hpos : posOf m0 < 25) (f : UInt64) {l : Nat} (hl : l < 4) :
    (nonceBatch (splatAll (w := 4) (tplOf m0)) (posOf m0) 3 f)[l]'(by simp [nonceBatch]; exact hl) =
      Keccak.lane (keccakF1600 (inS (tplOf m0) (posOf m0) f l)) 3 :=
  nonceBatch_getElem (tplOf m0) hpos 3 f l _


theorem toNat_min4 (u : UInt64) : (min u 4).toNat = min u.toNat 4 := by
  by_cases h : u ≤ 4
  · rw [show min u 4 = u from ite_eq_left h]
    have := UInt64.le_iff_toNat_le.mp h
    simp only [UInt64.reduceToNat] at this
    omega
  · rw [show min u 4 = 4 from ite_eq_right h]
    have := UInt64.le_iff_toNat_le.not.mp h
    simp only [UInt64.reduceToNat] at this ⊢
    omega

/-- **A lane passes**: the first of the batch's to pass is the answer. -/
theorem res_found (hpos : posOf m0 < 25) {f : UInt64} (hf : f < stopOf m0) {t : Nat}
    (ht : t < (min (stopOf m0 - f) 4).toNat) (hfail : ∀ l < t, tested m0 f l &&& maskOf m0 ≠ 0)
    (hpass : tested m0 f t &&& maskOf m0 = 0) : res m0 f = some (f + t.toUInt64) := by
  have h4 : (min (stopOf m0 - f) 4).toNat ≤ 4 := by rw [toNat_min4]; omega
  rw [res_batch hf]
  have hlen : ((nonceBatch (splatAll (w := 4) (tplOf m0)) (posOf m0) 3 f).take
      (min (stopOf m0 - f) (4 : Nat).toUInt64).toNat).length = (min (stopOf m0 - f) 4).toNat := by
    simp [nonceBatch]; omega
  have hget : ∀ l (h : l < (min (stopOf m0 - f) 4).toNat),
      ((nonceBatch (splatAll (w := 4) (tplOf m0)) (posOf m0) 3 f).take
        (min (stopOf m0 - f) (4 : Nat).toUInt64).toNat)[l]'(by rw [hlen]; exact h) = tested m0 f l := by
    intro l h
    rw [List.getElem_take]
    exact nonceBatch_lane hpos f (by omega)
  have : ((nonceBatch (splatAll (w := 4) (tplOf m0)) (posOf m0) 3 f).take
      (min (stopOf m0 - f) (4 : Nat).toUInt64).toNat).findIdx? (fun x ↦ x &&& maskOf m0 == 0) = some t := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by rw [hlen]; exact ht, by rw [hget t ht, hpass]; rfl, fun l hl => ?_⟩
    rw [hget l (by omega)]
    simpa using hfail l hl
  rw [this]

/-- **No lane of the last passes**: the next batch's answer. -/
theorem res_next (hpos : posOf m0 < 25) {f : UInt64} (hf : f < stopOf m0) {t : Nat}
    (hn : (min (stopOf m0 - f) 4).toNat = t + 1) (hfail : ∀ l ≤ t, tested m0 f l &&& maskOf m0 ≠ 0) :
    res m0 f = res m0 (saturatingAdd f 4) := by
  rw [res_batch hf]
  have : ((nonceBatch (splatAll (w := 4) (tplOf m0)) (posOf m0) 3 f).take
      (min (stopOf m0 - f) (4 : Nat).toUInt64).toNat).findIdx? (fun x ↦ x &&& maskOf m0 == 0) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    have h4 : t + 1 ≤ 4 := by rw [← hn, toNat_min4]; omega
    have hl' : l < t + 1 := by rw [← hn]; exact (by simpa [nonceBatch] using hl : _ ∧ _).1
    rw [List.getElem_take, nonceBatch_lane hpos f (by omega)]
    simpa [tested] using hfail l (by omega)
  rw [this]

end

end ProverAsm.Keccak.X64.FirstNonce
