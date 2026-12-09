module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.Fast.Owns

/-!
# leanXMSS's cells, key and signature reader, computable

The leanXMSS check is inline in `main`'s raw-signature loop `main_loop2`, so what soundness reads
(`B1/Sig/XmssSig.lean`) is read off an iteration's valuation `σ`, each name of the check's reference
(`XName`) at the value of `main_loop2` that owns it in the link's map, a dispatch's arm the exponent
of its word (`logGTWith`). The owners are a table (`XmssTabs.words`): the claim's cells `c 0..7`
(entries `0` to `7`), the windows `win 0..3` (`8` to `11`), the groups `grp 0..17` (`12` to `29`), the
stream's cells `st 0..80` (`30` to `110`). `xmssSigOfA T σ vals` is `xSigOf` of the map's names
(`xmssSigOfA_eq`).

The signature's hinted values (`XSlot`) are in no cell: each is the hinted value of the `KECCAK` row
whose registers are its instruction's `pc` and the iteration's frame pointer `fp`, one per
executed step but for a reused frame, where any of the step's rows fits (`rowVal`). A slot's `pc` is static per slot and arm (`xPcIdx`: the randomizer's row, a
chain's start row in its group's arm, a node's row in its window's arm), from a table of the
instructions' positions (`pcs`, from the emitter's layout of `main_loop2`). `xValsA_fits`: given the
generic facts that each executed slot instruction is a row at those registers and that every row
there holds its `KECCAK` with the row's value (`XRowsRun`), the values read fit (`XFits`).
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
def xmssSigOfA (T : XmssTabs) (σ : Val) (vals : XSlot → List UInt8) : LeanXmss.SignatureFields :=
  ⟨⟨xIdxA T σ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩,
    HashSig.ofLittleEndianBytes 18 (vals .rand),
    fun i => HashSig.ofLittleEndianBytes 18
      (if xDigitA T σ i.val = 3 then xEndA T σ i.val else vals (.chain i.val)),
    fun z => HashSig.ofLittleEndianBytes 18 (vals (.sib z.val))⟩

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
theorem xmssSigOfA_eq (vals : XSlot → List UInt8) : xmssSigOfA T σ vals = xSigOf (m.rho σ) vals := by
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

/-- The value of the row whose registers are `(pc, fp)`: the first such row's, eighteen zeros if none. -/
def rowVal (rows : List (Registers K × Vector UInt8 18)) (pc fp : K) : List UInt8 :=
  match rows.find? (fun r => decide (r.1 = ⟨pc, fp⟩)) with
  | some r => r.2.toList
  | none => List.replicate 18 0

theorem length_rowVal (rows : List (Registers K × Vector UInt8 18)) (pc fp : K) :
    (rowVal rows pc fp).length = 18 := by
  unfold rowVal
  split <;> simp

/-- **The value read is some row's at the registers**, when some row has them. -/
theorem rowVal_of {rows : List (Registers K × Vector UInt8 18)} {pc fp : K}
    (h : ∃ q, ∃ hq : q < rows.length, rows[q].1 = ⟨pc, fp⟩) :
    ∃ q, ∃ hq : q < rows.length, rows[q].1 = ⟨pc, fp⟩ ∧ rowVal rows pc fp = rows[q].2.toList := by
  unfold rowVal
  split
  · rename_i r hf
    have hp := List.find?_some hf
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    exact ⟨q, hq, of_decide_eq_true hp, rfl⟩
  · rename_i hn
    obtain ⟨q, hq, hr⟩ := h
    exact absurd (List.find?_eq_none.mp hn rows[q] (List.getElem_mem hq)) (by simp [hr])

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
def xValsA (T : XmssTabs) (pcs : Array ℕ) (rows : List (Registers K × Vector UInt8 18)) (fp : K)
    (σ : Val) (s : XSlot) : List UInt8 :=
  rowVal rows (xPc pcs s (xSlotArmA T σ s)) fp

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

/-- **The command holds at row `q` with the value `v`**: `CmdFits` at a named row. -/
def CmdFitsAt (rd : Reader) (ρ : XName → E) (c : Cmd XName) (q : ℕ) (v : List UInt8) : Prop :=
  match c with
  | .keccak msgs tok outs imm flags =>
    q < rd.rows ∧ KeccakAt rd q (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags ∧
      ∃ input, keccakInput flags (cellsOf flags (msgs.map (Tm.eval ρ))) (K.ofBits imm) (rd.prev q) v =
        some input ∧ rd.out q = keccakF1600 input
  | _ => False

theorem cmdFits_of_at {rd : Reader} {ρ : XName → E} {c : Cmd XName} {q : ℕ} {v : List UInt8}
    (h : CmdFitsAt rd ρ c q v) : CmdFits rd ρ c v := by
  unfold CmdFitsAt at h
  unfold CmdFits
  split at h
  · exact ⟨q, h⟩
  · exact h.elim

/-- **Each slot the check runs is a row at its instruction's registers, and every row there fits**:
the generic facts (an executed `KECCAK` step is a row at its registers; a row's step reads its cells
from the one memory, so its `KECCAK` holds with that row's hinted value) at the slots, the frame
pointer `fp` and the positions `pcs`. A step may run twice at the same registers (a reused frame):
any of its rows fits. -/
def XRowsRun (rd : Reader) (ρ : XName → E) (rows : List (Registers K × Vector UInt8 18)) (fp : K)
    (pcs : Array ℕ) : Prop :=
  ∀ s, xSlotRuns ρ s →
    (∃ q, ∃ hq : q < rows.length, rows[q].1 = ⟨xPc pcs s (xSlotArm ρ s), fp⟩) ∧
    ∀ q (hq : q < rows.length), rows[q].1 = ⟨xPc pcs s (xSlotArm ρ s), fp⟩ →
      CmdFitsAt rd ρ (xSlotCmd ρ s) q rows[q].2.toList

/-- **The decoded values fit their rows.** -/
theorem xValsA_fits {m : Map XName} (hd : distinct m.ent 0 = true) {T : XmssTabs} (hT : XmssOwn m T)
    (σ : Val) {rd : Reader} {rows : List (Registers K × Vector UInt8 18)} {fp : K} {pcs : Array ℕ}
    (hrun : XRowsRun rd (m.rho σ) rows fp pcs) :
    XFits rd (m.rho σ) (xValsA T pcs rows fp σ) := by
  have key : ∀ s, xSlotRuns (m.rho σ) s → xSlotArmA T σ s = xSlotArm (m.rho σ) s →
      CmdFits rd (m.rho σ) (xSlotCmd (m.rho σ) s) (xValsA T pcs rows fp σ s) := by
    intro s hs ha
    obtain ⟨hex, hall⟩ := hrun s hs
    obtain ⟨q, hq, hr, hv⟩ := rowVal_of hex
    unfold xValsA
    rw [ha, hv]
    exact cmdFits_of_at (hall q hq hr)
  refine ⟨fun s => length_rowVal _ _ _, key .rand trivial rfl, fun i hi h3 => ?_, fun z hz => ?_⟩
  · have hi' : i < 72 := hi
    exact key (.chain i) ⟨hi', h3⟩ (xArmA_eq hd hT σ (by omega))
  · have hz' : z < 32 := hz
    exact key (.sib z) hz' (xWinA_eq hd hT σ (by omega))

end
end LeanVM.Guest.Fast
