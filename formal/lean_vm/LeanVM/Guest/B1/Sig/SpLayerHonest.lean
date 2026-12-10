/-
  LeanVM.Guest.B1.Sig.SpLayerHonest

  `sp_layer`'s commands hold at the honest words of a call.
-/

module

public import LeanVM.Guest.B1.Sig.RowHonest
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
public import Statement.LeanVmGuestProver
public import LeanVM.Guest.B1.Sig.PackedStream
import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Guest.B1.Sig.Decide
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# `sp_layer`, honestly

A call of `sp_layer(c0, c1, kc, m0, m1)` (`spLayerRef`) on the words `args`, signing the value `M`
in the slot `(m0, m1)`, with the counter's hinted value `ctr` and chain `i`'s `vals i` (`SlData`):
the encoding row hashes `encPre ‖ M ‖ counter` (`encOut`), whose value's bytes are the groups'
(`byte`) and whose nibbles the chains' digits (`digit`); chain `i` walks from its value at its
digit to its end (`chainEnd`), over the steps' prefixes `pre i j`. The honest words (`slHonest`)
take the hinted stream `stream` and its last lane, the groups in the exponent, the range checks'
witnesses from memory, each arm's slots its chain's steps' outputs, the encoding and the product
group by group, and the key's blocks' states their rows' outputs.

`sl_honest_call`: when the call's cells give the encoding's and the chains' prefixes, `(m0, m1)`
holds `M`, the memory holds its first `256` words and the digits sum to the target, every command
holds, the counter and each chain's value fitting their rows (`SpLayerFits`): the stream's windows
hold the chains' ends (`sl_ends`, `PackedStream`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak LeanVM.Guest.Value

@[expose] public section

/-! ## A call's data -/

/-- **An honest call's data**: the call's five words, the encoding's prefix, chain `i`'s step `j`'s
prefix, the signed value, the counter's hinted value and the chains' hinted values. -/
structure SlData where
  args : List E
  encPre : List UInt8
  pre : ℕ → ℕ → List UInt8
  M : List UInt8
  ctr : Vector UInt8 18
  vals : ℕ → Vector UInt8 18

namespace SlData

variable (D : SlData)

/-- The encoding row's output. -/
def encOut : KeccakState := kout D.encPre (D.M ++ D.ctr.toList.take 4)

/-- Group `g`'s byte: the encoding's byte `g`. -/
def byte (g : ℕ) : ℕ := ((outputValue D.encOut).getD g 0).toNat

/-- Chain `i`'s digit: its group's byte's high nibble at `i` even, else its low. -/
def digit (i : ℕ) : ℕ := if i % 2 = 0 then D.byte (i / 2) / 16 else D.byte (i / 2) % 16

/-- Chain `i`'s end: its steps from its digit, from its value. -/
def chainEnd (i : ℕ) : List UInt8 := kWalk (D.pre i) (D.digit i) (15 - D.digit i) (D.vals i).toList

/-- The ends, packed: the key's input past its prefix. -/
def ends : List UInt8 := (List.range 36).flatMap D.chainEnd

/-- The hinted stream, the ends' cells (`Prover.packedStream`). -/
def stream : List E := Prover.packedStream D.ends

/-- Stream cell `m` as the guest forms it: the hinted cell, but the last, the hinted lane plus the
padding's first byte at `y`. -/
def stCell (m : ℕ) : E :=
  if m = spStreamCells - 1 then ofK ((D.stream.getD 40 0).limb 0) + yW else D.stream.getD m 0

/-- The encoding's cell after group `g` (`spEncTerm`). -/
def encdW : ℕ → E
  | 0 => spEncConst 0 (D.byte 0)
  | g + 1 => if (g + 1) % 16 = 0 then spEncConst (g + 1) (D.byte (g + 1))
      else if D.byte (g + 1) = 0 then encdW g else encdW g + spEncConst (g + 1) (D.byte (g + 1))

/-- The digit product after group `g` (`spProdTerm`). -/
def prodW : ℕ → E
  | 0 => word (2 ^ spDigitSum (D.byte 0)) 0
  | g + 1 => if spDigitSum (D.byte (g + 1)) = 0 then prodW g
      else prodW g * word (2 ^ spDigitSum (D.byte (g + 1))) 0

/-- The key's block `b`'s flags. -/
def blockFlags (b : ℕ) : KeccakFlags :=
  if b = 0 then .ofBits { odd := true, kp := true, st := true }
  else .ofBits { odd := b % 2 == 0, st := true, outOdd := b % 2 == 1 }

/-- The key's block `b`'s words, from the block before's cells `prev`. -/
def blockIns (b : ℕ) (prev : List E) : List E :=
  if b = 0 then
    [D.args.getD 0 0, D.args.getD 1 0, D.args.getD 2 0 + word spPkType 0, D.stCell 0, D.stCell 1,
      D.stCell 2, D.stCell 3, D.stCell 4, D.stCell 5, 0, 0, 0, 0]
  else
    (List.range 9).map (fun j => D.stCell ((17 * b + 1) / 2 - 3 + j) + prev.getD j 0) ++
      (List.range 4).map fun j => prev.getD (9 + j) 0

/-- The key's block `b`'s state cells. -/
def blockCells : ℕ → List E
  | 0 => List.ofFn (cellsOfState (keccakF1600 (rowIn (blockFlags 0) (D.blockIns 0 []) 0 D.ctr))
      (blockFlags 0).outOdd)
  | b + 1 => List.ofFn (cellsOfState (keccakF1600 (rowIn (blockFlags (b + 1))
      (D.blockIns (b + 1) (blockCells b)) 0 D.ctr)) (blockFlags (b + 1)).outOdd)

/-- The key's last block's flags. -/
def lastFlags : KeccakFlags := .ofBits { w0 := true, w1 := true, trunc := true }

/-- The key's last block's words. -/
def lastIns : List E :=
  let p := D.blockCells 4
  [D.stCell (spStreamCells - 1) + p.getD 0 0] ++ (List.range 7).map (fun j => p.getD (1 + j) 0) ++
    [word (2 ^ 63) 0 + p.getD 8 0] ++ (List.range 4).map fun j => p.getD (9 + j) 0

/-- The key's last block's output. -/
def keyOut : KeccakState := keccakF1600 (rowIn lastFlags D.lastIns 0 D.ctr)

end SlData

/-- **The honest words of a call's names**. -/
def slHonest (rd : Reader) (D : SlData) : LName → E
  | .c i => D.args.getD i 0
  | .kc => D.args.getD 2 0
  | .m j => D.args.getD (3 + j) 0
  | .enc j => if j = 0 then firstOutputCell D.encOut else secondOutputCell true D.encOut
  | .st m => D.stream.getD m 0
  | .lane => ofK ((D.stream.getD 40 0).limb 0)
  | .grp g => ofK (addressOfIndex (D.byte g))
  | .rc g j => if j = 0 then ofK (addressOfIndex (255 - D.byte g))
      else if j = 1 then memWord rd (D.byte g) else memWord rd (255 - D.byte g)
  | .cv i _ u =>
      let o := kout (D.pre i (D.digit i + u / 2)) (kWalk (D.pre i) (D.digit i) (u / 2) (D.vals i).toList)
      if u % 2 = 0 then firstOutputCell o else secondOutputCell true o
  | .prod g => D.prodW g
  | .encd g => D.encdW g
  | .state j => (D.blockCells (j / 13)).getD (j % 13) 0
  | .key j => if j = 0 then firstOutputCell D.keyOut else secondOutputCell true D.keyOut

variable {rd : Reader} {D : SlData}

theorem slHonest_spSt (m : ℕ) : (spSt m).eval (slHonest rd D) = D.stCell m := by
  unfold spSt SlData.stCell
  split <;> rfl

/-! ## The groups -/

theorem byte_lt (g : ℕ) : D.byte g < 256 := UInt8.toNat_lt _

theorem grpArm_eq (g : ℕ) : spGrpArm (slHonest rd D) g = D.byte g :=
  logG_eq (byte_lt g) (by norm_num) rfl

theorem bound256W_eq : bound256W = ofK (addressOfIndex 255) := by decide +kernel

theorem encd_eq (g : ℕ) : slHonest rd D (.encd g) = (spEncTerm g (D.byte g)).eval (slHonest rd D) := by
  cases g with
  | zero => simp [slHonest, SlData.encdW, spEncTerm, Tm.eval]
  | succ g =>
    simp only [slHonest, SlData.encdW, spEncTerm, Nat.add_sub_cancel]
    split_ifs <;> rfl

theorem prod_eq (g : ℕ) : slHonest rd D (.prod g) = (spProdTerm g (D.byte g)).eval (slHonest rd D) := by
  cases g with
  | zero => simp [slHonest, SlData.prodW, spProdTerm, Tm.eval]
  | succ g =>
    simp only [slHonest, SlData.prodW, spProdTerm, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> rfl

/-- **Chain `i`'s rows**, in its group's arm, its digit `d`: they hold, its first row at its value. -/
theorem sl_chain (hpre : ∀ i, ChainPre (D.args.getD 0 0) (D.args.getD 1 0) (D.args.getD 2 0) i 15 (D.pre i))
    (hend : ∀ i < 36, spEnd (slHonest rd D) i = D.chainEnd i) {i v : ℕ} (hi : i < 36) :
    Cmd.SatList rd (slHonest rd D) (spChain i v (D.digit i)) ∧
      (D.digit i < 15 → CmdFits (slHonest rd D) ((spChain i v (D.digit i)).headD noCmd) (D.vals i)) := by
  have hd : D.digit i < 16 := by
    have := byte_lt (D := D) (i / 2); unfold SlData.digit; split <;> omega
  unfold spChain
  by_cases h15 : D.digit i = 15
  · refine ⟨?_, fun h => absurd h15 (by omega)⟩
    rw [h15]
    simp [wotsChain, Cmd.SatList]
  · have hlt : D.digit i < 15 := by omega
    have h := wotsChain_honest (rd := rd) (ρ := slHonest rd D) (c0 := .v (.c 0)) (c1 := .v (.c 1))
      (cell := .v .kc) (slot := fun u => .v (.cv i v u)) (stream := spSt) (i := i)
      (pre := D.pre i) (v := D.vals i) hlt (hpre i) ?_ ?_
    · refine ⟨h.1, fun _ => ?_⟩
      rw [wotsChain_head hlt]
      exact h.2
    · intro k _
      simp only [Tm.eval, slHonest, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
        show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero]
      exact ⟨trivial, trivial⟩
    · have := hend i hi
      unfold spEnd at this
      rw [this]
      rfl

/-- **Group `g`'s dispatch** holds at its byte's arm. -/
theorem sl_group (hpre : ∀ i, ChainPre (D.args.getD 0 0) (D.args.getD 1 0) (D.args.getD 2 0) i 15 (D.pre i))
    (hend : ∀ i < 36, spEnd (slHonest rd D) i = D.chainEnd i) {g : ℕ} (hg : g < 18) :
    Cmd.Sat rd (slHonest rd D) (.match_ (.v (.grp g)) ((List.range 256).map (spGroup g))) := by
  refine (Cmd.satArms_iff 0 _).mpr ⟨D.byte g, by simpa using byte_lt g, by simp [Tm.eval, slHonest], ?_⟩
  simp only [List.getElem_map, List.getElem_range]
  have e0 : D.byte g / 16 = D.digit (2 * g) := by simp [SlData.digit]
  have e1 : D.byte g % 16 = D.digit (2 * g + 1) := by
    simp [SlData.digit, show (2 * g + 1) % 2 = 1 by omega, show (2 * g + 1) / 2 = g by omega]
  simp only [spGroup, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e0]; exact (sl_chain hpre hend (by omega)).1
  · rw [e1]; exact (sl_chain hpre hend (by omega)).1
  · exact encd_eq g
  · exact prod_eq g

/-! ## The encoding row -/

/-- The encoding row's words. -/
theorem sl_enc_cells :
    cellsOf (.ofBits { odd := true, w0 := true, w1 := true, trunc := true, kp := true, enc := true })
      ((([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spEncType), .v (.m 0), .v (.m 1), kn 0, kn 0, kn 0, kTop] ++
        capZero) : List (Tm LName)).map (Tm.eval (slHonest rd D))) =
      cells13 ((([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spEncType), .v (.m 0), .v (.m 1), kn 0, kn 0, kn 0,
        kTop] ++ capZero) : List (Tm LName)).map (Tm.eval (slHonest rd D))) := by
  obtain ⟨-, hst, hd, -⟩ := spEnc_flags
  funext c
  simp [cellsOf, KeccakFlagBits.unread, hst, hd]

/-- **The encoding row** holds at the counter's hinted value, writing the encoding's cells. -/
theorem sl_enc (henc : CmdPre (slHonest rd D) spEncCmd D.encPre)
    (hM : SlotOf (D.args.getD 3 0) (D.args.getD 4 0) D.M) :
    CmdFits (slHonest rd D) spEncCmd D.ctr := by
  obtain ⟨he, hst, hd, hst', hsw, hw0, hw1, htr⟩ := spEnc_flags
  have ht : OddTail (cells13 ((([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spEncType), .v (.m 0), .v (.m 1), kn 0,
      kn 0, kn 0, kTop] ++ capZero) : List (Tm LName)).map (Tm.eval (slHonest rd D))))
      (D.args.getD 3 0) (D.args.getD 4 0) 0 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun c hc => ?_⟩
    fin_cases c <;> first | rfl | (simp at hc)
  have hin := keccakInput_enc (v := D.ctr.toList) he henc hM ht (by simp)
  rw [← sl_enc_cells] at hin
  have h := keccakHolds_slot hst' hsw htr hin
  exact h

/-! ## The range checks -/

/-- **The groups' range checks** hold, on a memory holding its first `256` words. -/
theorem sl_ranges (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true) :
    Cmd.SatList rd (slHonest rd D) spRanges := by
  rw [spRanges, Cmd.satList_unroll]
  intro g _ _
  have hb := byte_lt (D := D) g
  refine ⟨range_honest (a := D.byte g) (n := 255) (by omega) (hm _ (by omega)) (hm _ (by omega)) rfl rfl
    rfl rfl ?_, trivial⟩
  simp only [Tm.eval]
  exact bound256W_eq

/-! ## The encoding's cells and the target -/

theorem e_ext {x z : E} (h0 : x.limb 0 = z.limb 0) (h1 : x.limb 1 = z.limb 1) : x = z := by
  rw [← ofLimbs_limb x, ← ofLimbs_limb z, h0, h1]

theorem k_ext {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; simp_all

theorem lane_firstOutputCell0 (o : KeccakState) : ((firstOutputCell o).limb 0).lane = Keccak.lane o 0 := by
  simp [firstOutputCell]

theorem lane_firstOutputCell1 (o : KeccakState) : ((firstOutputCell o).limb 1).lane = Keccak.lane o 1 := by
  simp [firstOutputCell]

/-- Byte `j` of a value's byte read back as a number. -/
theorem ofNat_byte (D : SlData) (g : ℕ) : UInt8.ofNat (D.byte g) = (outputValue D.encOut).getD g 0 := by
  simp [SlData.byte]

/-- **The encoding's low cell** is its groups' bytes `0` to `15`. -/
theorem sl_enc0 : firstOutputCell D.encOut = slHonest rd D (.encd 15) := by
  have henc : ∀ g < 18, slHonest rd D (.encd g) = (spEncTerm g (spGrpArm (slHonest rd D) g)).eval (slHonest rd D) :=
    fun g _ => by rw [grpArm_eq]; exact encd_eq g
  have hk : ∀ g < 18, spGrpArm (slHonest rd D) g < 256 := fun g _ => by rw [grpArm_eq]; exact byte_lt g
  have hl := sp_enc_low henc hk 15 (by omega)
  refine e_ext (k_ext ?_) (k_ext ?_) <;>
    apply eq_of_bytes <;> intro j hj
  · rw [lane_firstOutputCell0, (hl j hj).1, ite_eq_left (by omega), grpArm_eq, ofNat_byte,
      getD_outputValue _ (by omega)]
    simp [show j / 8 = 0 by omega, Nat.mod_eq_of_lt hj]
  · rw [lane_firstOutputCell1, (hl j hj).2, ite_eq_left (by omega), grpArm_eq, ofNat_byte,
      getD_outputValue _ (by omega)]
    simp [show (8 + j) / 8 = 1 by omega, show (8 + j) % 8 = j by omega]

theorem encdW_limb1 : (D.encdW 17).limb 1 = 0 := by
  have h16 : (D.encdW 16).limb 1 = 0 := by
    simp [SlData.encdW, spEncConst, word, show K.ofBits 0 = 0 from rfl]
  have hc : (spEncConst 17 (D.byte 17)).limb 1 = 0 := by
    simp [spEncConst, word, show K.ofBits 0 = 0 from rfl]
  show (if (16 + 1) % 16 = 0 then _ else if D.byte (16 + 1) = 0 then D.encdW 16
    else D.encdW 16 + spEncConst (16 + 1) (D.byte (16 + 1))).limb 1 = 0
  simp only [show (16 + 1) % 16 = 1 by rfl, one_ne_zero, ↓reduceIte]
  split_ifs
  · exact h16
  · rw [limb_add, h16, hc, add_zero]

/-- **The encoding's high cell** is its groups' bytes `16` and `17`. -/
theorem sl_enc1 : secondOutputCell true D.encOut = slHonest rd D (.encd 17) := by
  have henc : ∀ g < 18, slHonest rd D (.encd g) = (spEncTerm g (spGrpArm (slHonest rd D) g)).eval (slHonest rd D) :=
    fun g _ => by rw [grpArm_eq]; exact encd_eq g
  have hk : ∀ g < 18, spGrpArm (slHonest rd D) g < 256 := fun g _ => by rw [grpArm_eq]; exact byte_lt g
  have hh := sp_enc_high henc hk
  refine e_ext (k_ext ?_) ?_
  · apply eq_of_bytes
    intro j hj
    rw [hh j hj, grpArm_eq, grpArm_eq, ofNat_byte, ofNat_byte, (slotOf_output D.encOut).last,
      byteOf_valueWindow _ _ hj]
    have hl := length_outputValue D.encOut
    interval_cases j <;> simp [List.getD_eq_getElem?_getD, hl]
  · simp only [secondOutputCell, ↓reduceIte, limb_ofK]
    exact (encdW_limb1 (D := D)).symm

/-- **The groups**: each dispatch at its byte's arm, the encoding's cells, and the target when the
digits sum to it. -/
theorem sl_groups (hpre : ∀ i, ChainPre (D.args.getD 0 0) (D.args.getD 1 0) (D.args.getD 2 0) i 15 (D.pre i))
    (hend : ∀ i < 36, spEnd (slHonest rd D) i = D.chainEnd i)
    (hsum : (Finset.range 18).sum (fun g => spDigitSum (D.byte g)) = 340) :
    Cmd.SatList rd (slHonest rd D) spGroups := by
  rw [spGroups, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun g _ hg => ⟨sl_group hpre hend hg, trivial⟩, ?_⟩
  have hk : ∀ g < 18, spGrpArm (slHonest rd D) g < 256 := fun g _ => by rw [grpArm_eq]; exact byte_lt g
  have hp : ∀ g < 18, slHonest rd D (.prod g) =
      (spProdTerm g (spGrpArm (slHonest rd D) g)).eval (slHonest rd D) := fun g _ => by
    rw [grpArm_eq]; exact prod_eq g
  have ht := sp_prod_eval hk hp 17 (by omega)
  simp only [grpArm_eq] at ht
  rw [hsum] at ht
  refine ⟨?_, ?_, ?_, trivial⟩
  · show slHonest rd D (.enc 0) = slHonest rd D (.encd 15)
    exact sl_enc0
  · show slHonest rd D (.enc 1) = slHonest rd D (.encd 17)
    exact sl_enc1
  · show slHonest rd D (.prod 17) = spTargetW
    rw [ht, spTargetW_eq_addr]

/-! ## The key's blocks -/

theorem plain_block {b : ℕ} (hb : b ≠ 0) : plainFlags (SlData.blockFlags b) = true := by
  unfold SlData.blockFlags
  rw [ite_eq_right hb]
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h] <;> decide

theorem plain_last : plainFlags SlData.lastFlags = true := by decide

theorem blockCells_succ (b : ℕ) : D.blockCells (b + 1) = List.ofFn (cellsOfState (keccakF1600
    (rowIn (SlData.blockFlags (b + 1)) (D.blockIns (b + 1) (D.blockCells b)) 0 D.ctr))
    (SlData.blockFlags (b + 1)).outOdd) := rfl

theorem length_blockCells : ∀ b, (D.blockCells b).length = 13
  | 0 => by simp [SlData.blockCells]
  | b + 1 => by rw [blockCells_succ]; simp

/-- A state name's word: its block's cell. -/
theorem state_eval (b j : ℕ) (hj : j < 13) :
    (spS (13 * b + j)).eval (slHonest rd D) = (D.blockCells b).getD j 0 := by
  show (D.blockCells ((13 * b + j) / 13)).getD ((13 * b + j) % 13) 0 = _
  rw [show (13 * b + j) / 13 = b by omega, show (13 * b + j) % 13 = j by omega]

/-- A block's state run, as words: its cells. -/
theorem stateRun_eval (b : ℕ) : (spStateRun b).map (Tm.eval (slHonest rd D)) = D.blockCells b := by
  refine List.ext_getElem (by simp [spStateRun, length_blockCells]) fun j h1 h2 => ?_
  simp only [spStateRun, List.length_map, List.length_range] at h1
  simp only [spStateRun, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
  rw [state_eval b j h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **Block `b`, `1 ≤ b ≤ 4`**, holds: a plain row over the stream's cells and the state before. -/
theorem sl_block {b : ℕ} (hb1 : 1 ≤ b) :
    Cmd.Sat rd (slHonest rd D) (.keccak ((List.range 9).map (fun j => .add (spSt ((17 * b + 1) / 2 - 3 + j))
        (spS (13 * (b - 1) + j))) ++ (List.range 4).map (fun j => spS (13 * (b - 1) + 9 + j))) (spStateRun b) 0
      (.ofBits { odd := b % 2 == 0, st := true, outOdd := b % 2 == 1 })) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb1
  have hf : (KeccakFlags.ofBits { odd := (c + 1) % 2 == 0, st := true, outOdd := (c + 1) % 2 == 1 }) =
      SlData.blockFlags (c + 1) := by simp [SlData.blockFlags]
  have hins : ((List.range 9).map (fun j => Tm.add (spSt ((17 * (c + 1) + 1) / 2 - 3 + j))
      (spS (13 * (c + 1 - 1) + j))) ++ (List.range 4).map (fun j => spS (13 * (c + 1 - 1) + 9 + j))).map
        (Tm.eval (slHonest rd D)) = D.blockIns (c + 1) (D.blockCells c) := by
    rw [List.map_append, SlData.blockIns, ite_eq_right (Nat.add_one_ne_zero c), Nat.add_sub_cancel]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      show (spSt _).eval _ + (spS (13 * c + j)).eval _ = _
      rw [slHonest_spSt, state_eval c j (by simp at hj; omega)]
    · rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      show (spS (13 * c + 9 + j)).eval _ = _
      rw [show 13 * c + 9 + j = 13 * c + (9 + j) by omega, state_eval c (9 + j) (by simp at hj; omega)]
  have hst : (SlData.blockFlags (c + 1)).st = true := by
    rcases Nat.mod_two_eq_zero_or_one (c + 1) with h | h <;> simp [SlData.blockFlags, h] <;> decide
  rw [hf]
  refine keccak_sat (v := D.ctr) (by simp) (by simp [spStateRun, keccakOutCount, hst]) ?_
  show KeccakHolds _ _ _ _ _
  rw [hins, stateRun_eval, blockCells_succ]
  refine keccakHolds_st hst ?_
  rw [keccakInput_plain (plain_block (Nat.add_one_ne_zero c))]
  rfl

theorem spBlocks_eq : spBlocks = 6 := rfl

theorem spStreamCells_eq : spStreamCells = 41 := rfl

/-- **The key's first block** holds: a fresh odd row over the prefix's cells and the stream's first
six. -/
theorem sl_block0 (h0 : (D.args.getD 0 0).limb 0 = 0) :
    Cmd.Sat rd (slHonest rd D) (.keccak ([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spPkType), spSt 0, spSt 1,
      spSt 2, spSt 3, spSt 4, spSt 5] ++ capZero) (spStateRun 0) 0 (.ofBits { odd := true, kp := true, st := true })) := by
  have hf : (KeccakFlags.ofBits { odd := true, kp := true, st := true }) = SlData.blockFlags 0 := rfl
  have hins : (([.v (.c 0), .v (.c 1), .add (.v .kc) (kn spPkType), spSt 0, spSt 1, spSt 2, spSt 3, spSt 4,
      spSt 5] ++ capZero : List (Tm LName))).map (Tm.eval (slHonest rd D)) = D.blockIns 0 [] := by
    simp [SlData.blockIns, slHonest_spSt, capZero, Tm.eval, slHonest, word_zero]
  have hst : (SlData.blockFlags 0).st = true := by decide
  have hd : (KeccakFlags.ofBits { odd := true, st := true, kp := true }).dig = false := by decide
  rw [hf]
  refine keccak_sat (v := D.ctr) (by simp [capZero]) (by simp [spStateRun, keccakOutCount, hst]) ?_
  show KeccakHolds _ _ _ _ _
  rw [hins, stateRun_eval]
  refine keccakHolds_st hst (keccakInput_isSome (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ _ _)
  simpa [cellsOf, cells13, SlData.blockIns, KeccakFlagBits.unread, SlData.blockFlags, hd] using h0

/-- **The key's last block** holds: the stream's last cell and the padding over the fifth block's
state, writing the key's slot. -/
theorem sl_last : Cmd.Sat rd (slHonest rd D) spKeyLast := by
  have hins : ([.add (spSt (spStreamCells - 1)) (spS (13 * (spBlocks - 2)))] ++
      (List.range 7).map (fun j => spS (13 * (spBlocks - 2) + 1 + j)) ++
      [.add (kn (2 ^ 63)) (spS (13 * (spBlocks - 2) + 8))] ++
      (List.range 4).map (fun j => spS (13 * (spBlocks - 2) + 9 + j)) : List (Tm LName)).map
        (Tm.eval (slHonest rd D)) = D.lastIns := by
    simp only [spBlocks_eq, List.map_append, List.map_cons, List.map_nil, List.map_map, SlData.lastIns]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
    · show [(spSt _).eval _ + (spS (13 * 4 + 0)).eval _] = _
      rw [slHonest_spSt, state_eval 4 0 (by omega)]
    · refine List.map_congr_left fun j hj => ?_
      show (spS (13 * (6 - 2) + 1 + j)).eval _ = _
      rw [show 13 * (6 - 2) + 1 + j = 13 * 4 + (1 + j) by omega, state_eval 4 (1 + j) (by simp at hj; omega)]
    · show [word (2 ^ 63) 0 + (spS (13 * 4 + 8)).eval _] = _
      rw [state_eval 4 8 (by omega)]
    · refine List.map_congr_left fun j hj => ?_
      show (spS (13 * (6 - 2) + 9 + j)).eval _ = _
      rw [show 13 * (6 - 2) + 9 + j = 13 * 4 + (9 + j) by omega, state_eval 4 (9 + j) (by simp at hj; omega)]
  have hI := keccakInput_plain plain_last (cellsOf SlData.lastFlags D.lastIns) (K.ofBits 0) D.ctr.toList
  have hh := keccakHolds_slot (by decide) (by decide) (by decide) hI
  rw [← rowIn_eq hI] at hh
  refine keccak_sat (v := D.ctr) (by simp [spStreamCells_eq]) (by decide) ?_
  show KeccakHolds SlData.lastFlags _ _ _ _
  rw [hins]
  exact hh

/-- **The key's blocks** hold. -/
theorem sl_key (h0 : (D.args.getD 0 0).limb 0 = 0) : Cmd.SatList rd (slHonest rd D) spKey := by
  rw [spKey, Cmd.satList_append, Cmd.satList_cons, satList_map]
  refine ⟨⟨sl_block0 h0, fun b hb => ?_⟩, sl_last, trivial⟩
  exact sl_block (List.mem_range'_1.mp hb).1

/-! ## A call -/

/-- **An honest call's commands hold**: with the encoding's and the chains' prefixes in the call's
cells, `M` in its slot, a memory holding its first `256` words, the stream's windows holding the
chains' ends and the digits summing to the target, `sp_layer`'s commands hold at the honest words,
the counter fitting the encoding row and each chain's value its first row, a chain at its top digit
its value its end. -/
theorem sl_honest (henc : CmdPre (slHonest rd D) spEncCmd D.encPre)
    (hM : SlotOf (D.args.getD 3 0) (D.args.getD 4 0) D.M)
    (hpre : ∀ i, ChainPre (D.args.getD 0 0) (D.args.getD 1 0) (D.args.getD 2 0) i 15 (D.pre i))
    (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    (hend : ∀ i < 36, spEnd (slHonest rd D) i = D.chainEnd i)
    (hsum : (Finset.range 18).sum (fun g => spDigitSum (D.byte g)) = 340) :
    Cmd.SatList rd (slHonest rd D) spLayerRef.body ∧ CmdFits (slHonest rd D) spEncCmd D.ctr ∧
      ∀ i < Sphincs.chainCount, if spDigit (slHonest rd D) i = 15 then (D.vals i).toList = spEnd (slHonest rd D) i
        else CmdFits (slHonest rd D) (spChainCmd (slHonest rd D) i) (D.vals i) := by
  have h0 : (D.args.getD 0 0).limb 0 = 0 := henc.low0
  have hfe := sl_enc henc hM
  refine ⟨?_, hfe, fun i hi => ?_⟩
  · show Cmd.SatList rd (slHonest rd D) ((spEncCmd :: .inK (.v .lane) (.v .lane) :: spRanges) ++ spGroups ++ spKey)
    rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_cons]
    refine ⟨⟨⟨keccak_sat (by simp [capZero]) (by decide) hfe, ⟨?_, ?_⟩, sl_ranges hm⟩, sl_groups hpre hend hsum⟩,
      sl_key h0⟩ <;> exact (isInK_iff _).mpr ⟨_, rfl⟩
  · have hdig : spDigit (slHonest rd D) i = D.digit i := by simp [spDigit, SlData.digit, grpArm_eq]
    rw [hdig]
    split
    · rename_i h15
      rw [hend i hi, SlData.chainEnd, h15]
      rfl
    · rename_i h15
      have hc := (sl_chain (rd := rd) (v := spGrpArm (slHonest rd D) (i / 2)) hpre hend hi).2 (by
        have : D.digit i < 16 := by
          have := byte_lt (D := D) (i / 2); unfold SlData.digit; split <;> omega
        omega)
      unfold spChainCmd
      rw [hdig]
      exact hc

/-! ## The stream -/

theorem kWalk_length (pre : ℕ → List UInt8) : ∀ (j n : ℕ) (x : List UInt8), x.length = 18 →
    (kWalk pre j n x).length = 18
  | _, 0, _, h => h
  | j, n + 1, _, _ => kWalk_length pre (j + 1) n _ (length_outputValue _)

theorem chainEnd_length (i : ℕ) : (D.chainEnd i).length = 18 := kWalk_length _ _ _ _ (by simp)

theorem ends_length : D.ends.length = 648 := by
  simp only [SlData.ends, List.length_flatMap, chainEnd_length]
  simp

theorem yW_limbs : yW.limb 0 = 0 ∧ yW.limb 1 = K.ofBits 1 := by decide +kernel

/-- **The stream cells as the guest forms them** are the hinted stream's, the last one too. -/
theorem stCell_eq {m : ℕ} (hm : m ≤ 40) : D.stCell m = D.stream.getD m 0 := by
  unfold SlData.stCell
  rw [spStreamCells_eq]
  split
  · rename_i h
    obtain rfl : m = 40 := by omega
    refine e_ext ?_ ?_
    · simp [limb_add, yW_limbs.1]
    · rw [limb_add, yW_limbs.2, SlData.stream, packedStream_cell40 _ ends_length]
      simp
  · rfl

/-- **The stream's windows hold the chains' ends.** -/
theorem sl_ends {i : ℕ} (hi : i < 36) : spEnd (slHonest rd D) i = D.chainEnd i := by
  unfold spEnd
  dsimp only
  rw [slHonest_spSt, slHonest_spSt, show (48 + 18 * i) / 16 - 3 = 18 * i / 16 by omega,
    stCell_eq (by omega), stCell_eq (by omega)]
  rw [SlData.stream, packedStream_window _ (by rw [ends_length]; omega)
    (by rw [ends_length]; simp [Prover.streamCells, rate]; omega)]
  exact flatMap_drop_take D.chainEnd chainEnd_length 36 i hi

/-- **An honest call's commands hold** (`sl_honest`, its stream the chains' ends packed). -/
theorem sl_honest_call (henc : CmdPre (slHonest rd D) spEncCmd D.encPre)
    (hM : SlotOf (D.args.getD 3 0) (D.args.getD 4 0) D.M)
    (hpre : ∀ i, ChainPre (D.args.getD 0 0) (D.args.getD 1 0) (D.args.getD 2 0) i 15 (D.pre i))
    (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    (hsum : (Finset.range 18).sum (fun g => spDigitSum (D.byte g)) = 340) :
    Cmd.SatList rd (slHonest rd D) spLayerRef.body ∧ CmdFits (slHonest rd D) spEncCmd D.ctr ∧
      ∀ i < Sphincs.chainCount, if spDigit (slHonest rd D) i = 15 then (D.vals i).toList = spEnd (slHonest rd D) i
        else CmdFits (slHonest rd D) (spChainCmd (slHonest rd D) i) (D.vals i) :=
  sl_honest henc hM hpre hm (fun _ hi => sl_ends hi) hsum

end
end LeanVM.Guest.B1.Sig
