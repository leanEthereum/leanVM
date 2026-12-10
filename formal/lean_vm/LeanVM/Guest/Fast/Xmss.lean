module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.Fast.Owns
public import LeanVM.Guest.Fast.KeccakRan

/-!
# leanXMSS's cells, key and signature reader, computable

The leanXMSS check is inline in `main`'s raw-signature loop `main_loop2`, so what soundness reads
(`B1/Sig/XmssSig.lean`) is read off an iteration's valuation `σ`, each name of the check's reference
(`XName`) at the value of `main_loop2` that owns it in the link's map, a dispatch's arm the exponent
of its word (`logGTWith`). The owners are a table (`XmssTabs.words`): the claim's cells `c 0..7`
(entries `0` to `7`), the windows `win 0..3` (`8` to `11`), the groups `grp 0..17` (`12` to `29`), the
stream's cells `st 0..80` (`30` to `110`). `xmssSigOfA T σ vals` is `xSigOf` of the map's names
(`xmssSigOfA_eq`).

The signature's hinted values (`XSlot`) are in no cell: each is the hinted value of the `KECCAK`
step whose registers are its instruction's `pc` and the iteration's frame pointer `fp` (`xValsA`,
the execution's hinted values `free`). A slot's `pc` is static per slot and arm (`xPcIdx`: the
randomizer's row, a chain's start row in its group's arm, a node's row in its window's arm), from a
table of the instructions' positions (`pcs`, from the emitter's layout of `main_loop2`).
`cmdFits_of_ran`: a command whose `KECCAK` ran on its words holds with its step's hinted value
(`KeccakRan`, `executeWith`'s check). `xValsA_fits`: when each running slot's command holds with
the value at its registers (`XRan`), the values read fit (`XFits`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Sig

@[expose] public section

/-- leanXMSS's owner table, as an array, and the lanes of `g^k`. -/
structure XmssTabs where
  lanes : List ℕ
  words : Array ℕ

/-- The word at the value `T.words[j]`. -/
def xWordA (T : XmssTabs) (σ : Val) (j : ℕ) : E := σ (.n (T.words.getD j 0))

/-- The claim's eight cells. -/
def xCsA (T : XmssTabs) (σ : Val) : List E := (List.range 8).map (xWordA T σ)

/-- The arm window `w`'s word names, below `256`. -/
def xWinA (T : XmssTabs) (σ : Val) (w : ℕ) : ℕ := logGTWith T.lanes (xWordA T σ (8 + w)) 256

/-- Group `g`'s byte. -/
def xArmA (T : XmssTabs) (σ : Val) (g : ℕ) : ℕ := logGTWith T.lanes (xWordA T σ (12 + g)) 256

/-- The leaf index the windows spell. -/
def xIdxA (T : XmssTabs) (σ : Val) : ℕ :=
  xWinA T σ 0 + 2 ^ 8 * xWinA T σ 1 + 2 ^ 16 * xWinA T σ 2 + 2 ^ 24 * xWinA T σ 3

/-- Chain `i`'s digit. -/
def xDigitA (T : XmssTabs) (σ : Val) (i : ℕ) : ℕ := byteDigit (xArmA T σ (i / 4)) (i % 4)

/-- Chain `i`'s end, the stream's window. -/
def xEndA (T : XmssTabs) (σ : Val) (i : ℕ) : List UInt8 :=
  streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ (xWordA T σ (30 + xEndCell i))
    (xWordA T σ (30 + (xEndCell i + 1)))

/-- **The leanXMSS signature `main_loop2`'s check reads**, off its valuation `σ` and the hinted
values `vals`. -/
def xmssSigOfA (T : XmssTabs) (σ : Val) (vals : XSlot → Vector UInt8 18) : LeanXmss.SignatureFields :=
  ⟨⟨xIdxA T σ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩,
    HashSig.ofLittleEndianBytes 18 (vals .rand).toList,
    fun i => HashSig.ofLittleEndianBytes 18
      (if xDigitA T σ i.val = 3 then xEndA T σ i.val else (vals (.chain i.val)).toList),
    fun z => HashSig.ofLittleEndianBytes 18 (vals (.sib z.val)).toList⟩

/-- A slot of the signature: the randomizer, a chain below `72`, a node below `32`. -/
def xSlotValid : XSlot → Prop
  | .rand => True
  | .chain i => i < 72
  | .sib z => z < 32

/-! ## The readers are the names' -/

/-- The name of `words`' entry `j`. -/
def xWordName (j : ℕ) : Option XName :=
  if j < 8 then some (.c j) else if j < 12 then some (.win (j - 8))
  else if j < 30 then some (.grp (j - 12)) else if j < 111 then some (.st (j - 30)) else none

/-- **The tables hold the map's owners** of every name the readers read. -/
structure XmssOwn (m : Map XName) (T : XmssTabs) : Prop where
  lanes : T.lanes = gLanes
  words : ∀ j < 111, ∀ x, xWordName j = some x → OwnsIn m (T.words.getD j 0) x

section Eq

variable {m : Map XName} (hd : distinct m.ent 0 = true) {T : XmssTabs} (hT : XmssOwn m T)
  (σ : Val)

include hd hT

theorem xWordA_eq {j : ℕ} (hj : j < 111) {x : XName} (hx : xWordName j = some x) :
    xWordA T σ j = m.rho σ x :=
  (owns_rho hd σ (hT.words j hj x hx)).symm

/-- **The cells reader is the names'.** -/
theorem xCsA_eq : xCsA T σ = xCs (m.rho σ) := by
  unfold xCsA xCs
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 8 := List.mem_range.mp hi
  exact xWordA_eq hd hT σ (by omega) (by simp [xWordName, hi])

theorem xWinA_eq {w : ℕ} (hw : w < 4) : xWinA T σ w = xWin (m.rho σ) w := by
  rw [xWinA, hT.lanes, xWordA, logGTWith_owns hd σ (hT.words (8 + w) (by omega) (.win w)
    (by simp [xWordName, show ¬ 8 + w < 8 by omega, show 8 + w < 12 by omega]))]
  rfl

theorem xArmA_eq {g : ℕ} (hg : g < 18) : xArmA T σ g = xArm (m.rho σ) g := by
  rw [xArmA, hT.lanes, xWordA, logGTWith_owns hd σ (hT.words (12 + g) (by omega) (.grp g)
    (by simp [xWordName, show ¬ 12 + g < 8 by omega, show ¬ 12 + g < 12 by omega,
      show 12 + g < 30 by omega]))]
  rfl

theorem xIdxA_eq : xIdxA T σ = xIdx (m.rho σ) := by
  unfold xIdxA xIdx
  rw [xWinA_eq hd hT σ (by omega), xWinA_eq hd hT σ (by omega), xWinA_eq hd hT σ (by omega),
    xWinA_eq hd hT σ (by omega)]

theorem xDigitA_eq {i : ℕ} (hi : i < 72) : xDigitA T σ i = xDigit (m.rho σ) i := by
  unfold xDigitA xDigit
  rw [xArmA_eq hd hT σ (by omega)]

theorem xEndA_eq {i : ℕ} (hi : i < 72) : xEndA T σ i = xEnd (m.rho σ) i := by
  have hc : xEndCell i + 1 < 81 := by unfold xEndCell; omega
  unfold xEndA xEnd
  rw [xWordA_eq hd hT σ (j := 30 + xEndCell i) (x := .st (xEndCell i)) (by omega) (by
      simp [xWordName, show ¬ 30 + xEndCell i < 8 by omega, show ¬ 30 + xEndCell i < 12 by omega,
        show ¬ 30 + xEndCell i < 30 by omega, show 30 + xEndCell i < 111 by omega]),
    xWordA_eq hd hT σ (j := 30 + (xEndCell i + 1)) (x := .st (xEndCell i + 1)) (by omega) (by
      simp [xWordName, show ¬ 30 + (xEndCell i + 1) < 8 by omega,
        show ¬ 30 + (xEndCell i + 1) < 12 by omega, show ¬ 30 + (xEndCell i + 1) < 30 by omega,
        show 30 + (xEndCell i + 1) < 111 by omega])]

/-- **The signature reader is `xSigOf` of the map's names**, for any hinted values. -/
theorem xmssSigOfA_eq (vals : XSlot → Vector UInt8 18) : xmssSigOfA T σ vals = xSigOf (m.rho σ) vals := by
  unfold xmssSigOfA xSigOf
  congr 1
  · exact Fin.ext (congrArg (· % LeanXmss.lifetime) (xIdxA_eq hd hT σ))
  · funext i
    rw [xDigitA_eq hd hT σ i.isLt, xEndA_eq hd hT σ i.isLt]

end Eq

/-! ## The table, checked -/

/-- **`XmssOwn`'s table, decided**: its size, and one pass over it. -/
def xmssOwnB (m : Map XName) (T : XmssTabs) : Bool :=
  decide (111 ≤ T.words.size) && ownsFrom m xWordName 0 T.words.toList

/-- **The table holds the map's owners**, from the decided check. -/
theorem xmssOwn_of {m : Map XName} {T : XmssTabs} (hl : T.lanes = gLanes) (h : xmssOwnB m T = true) :
    XmssOwn m T := by
  simp only [xmssOwnB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hl, fun j hj x hx => ownsFrom_array h.2 (by omega) hx⟩

/-! ## The hinted values, by registers -/

/-- A slot's arm: a chain's group's, a node's window's. -/
noncomputable def xSlotArm (ρ : XName → E) : XSlot → ℕ
  | .rand => 0
  | .chain i => xArm ρ (i / 4)
  | .sib z => xWin ρ (z / 8)

/-- A slot's arm, off the frame. -/
def xSlotArmA (T : XmssTabs) (σ : Val) : XSlot → ℕ
  | .rand => 0
  | .chain i => xArmA T σ (i / 4)
  | .sib z => xWinA T σ (z / 8)

/-- The entry of `pcs` holding slot `s`'s instruction's position in arm `k`: the randomizer's row at
`0`, node `z`'s at `1 + 256 z + k`, chain `i`'s start at `8193 + 256 i + k`. -/
def xPcIdx : XSlot → ℕ → ℕ
  | .rand, _ => 0
  | .sib z, k => 1 + 256 * z + k
  | .chain i, k => 8193 + 256 * i + k

/-- The `pc` of slot `s`'s instruction in arm `k`: `g` to its position. -/
def xPc (pcs : Array ℕ) (s : XSlot) (k : ℕ) : K := addressOfIndex (pcs.getD (xPcIdx s k) 0)

/-- **The hinted values the decoder reads**: each slot's at its instruction's registers. -/
def xValsA (T : XmssTabs) (pcs : Array ℕ) (free : Registers K → Vector UInt8 18) (fp : K) (σ : Val)
    (s : XSlot) : Vector UInt8 18 :=
  free ⟨xPc pcs s (xSlotArmA T σ s), fp⟩

/-- A slot's `KECCAK` command: the randomizer's row, a chain's start row, a node's row. The
randomizer's is the digest's row (`xRandCmd`), the one place it is named. -/
noncomputable def xSlotCmd (ρ : XName → E) : XSlot → Cmd XName
  | .rand => xRandCmd
  | .chain i => xChainCmd ρ i
  | .sib z => xNodeCmd ρ z

/-- The slots the check runs: the randomizer's, each chain's start below its top digit, each node. -/
noncomputable def xSlotRuns (ρ : XName → E) : XSlot → Prop
  | .rand => True
  | .chain i => i < 72 ∧ xDigit ρ i ≠ 3
  | .sib z => z < 32

/-- **Each slot the check runs holds with the hinted value at its instruction's registers**: the
positions `pcs`, the frame pointer `fp`, the hinted values `free`. -/
def XRan (ρ : XName → E) (free : Registers K → Vector UInt8 18) (fp : K) (pcs : Array ℕ) : Prop :=
  ∀ s, xSlotRuns ρ s → CmdFits ρ (xSlotCmd ρ s) (free ⟨xPc pcs s (xSlotArm ρ s), fp⟩)

/-- **The slots hold when each running slot's `KECCAK` ran at its position.** -/
theorem xRan_of_ran {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {ρ : XName → E} {fp : K} {pcs : Array ℕ}
    (h : ∀ s, xSlotRuns ρ s →
      KeccakRan prog L free (pcs.getD (xPcIdx s (xSlotArm ρ s)) 0) fp ρ (xSlotCmd ρ s)) :
    XRan ρ free fp pcs :=
  fun s hs ↦ cmdFits_of_ran (h s hs)

/-- **The decoded values fit the check's commands.** -/
theorem xValsA_fits {m : Map XName} (hd : distinct m.ent 0 = true) {T : XmssTabs} (hT : XmssOwn m T)
    (σ : Val) {free : Registers K → Vector UInt8 18} {fp : K} {pcs : Array ℕ}
    (hrun : XRan (m.rho σ) free fp pcs) : XFits (m.rho σ) (xValsA T pcs free fp σ) := by
  have key : ∀ s, xSlotRuns (m.rho σ) s → xSlotArmA T σ s = xSlotArm (m.rho σ) s →
      CmdFits (m.rho σ) (xSlotCmd (m.rho σ) s) (xValsA T pcs free fp σ s) := by
    intro s hs ha
    unfold xValsA
    rw [ha]
    exact hrun s hs
  refine ⟨key .rand trivial rfl, fun i hi h3 => ?_, fun z hz => ?_⟩
  · have hi' : i < 72 := hi
    exact key (.chain i) ⟨hi', h3⟩ (xArmA_eq hd hT σ (by omega))
  · have hz' : z < 32 := hz
    exact key (.sib z) hz' (xWinA_eq hd hT σ (by omega))

end
end LeanVM.Guest.Fast
