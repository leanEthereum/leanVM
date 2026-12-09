/-
  LeanVM.Guest.B1.Sig.XmssWots

  `verify_lean_xmss`'s one-time signature, from its commands: each chain's end is the chain
  recovered from its value, and the digit groups spell the digest's bytes and sum to the target.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.KRow
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.CoreKeccak
import Common.Codec
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_xmss`'s one-time signature

Every chain row (`lx_chain`) is a fresh odd `KECCAK` over `P ‖ ADRSc ‖ value`: `chain_rowPrefix`
gives its first 40 bytes (`P`'s cells, the key's cell read big endian, the immediate), KRow its
input, `chain_value` its output's value as `Th`'s 18 bytes. A chain at digit `d` is a `start` row
on the hinted value, then `chain` rows each continuing the row its token names, the last writing
the end into the stream (`chain_sound`). A group's dispatch takes the arm of its byte
(`group_arm`); the products and the encodings the arms assign spell the digit sum
(`digit_sum`) and the digest's bytes (`digest_bytes`). `xGroups_sound` gathers them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## A chain step's prefix -/

/-- `P`'s 18 bytes then a chain step's address: chain `i`, step `j`, key `idx`. -/
def chainPre (P : HashSig.PublicParameter) (idx i j : ℕ) : List UInt8 :=
  HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes (LeanXmss.addressFields 0 idx i j)

theorem length_chainPre (P : HashSig.PublicParameter) (idx i j : ℕ) : (chainPre P idx i j).length = 40 := by
  simp [chainPre, HashSig.littleEndianBytes, LeanXmss.addressBytes, HashSig.bigEndianBytes]

/-- **A chain row's prefix**: `P`'s cells, the key's cell read big endian, the immediate. -/
theorem chain_rowPrefix {f : KeccakFlags} (hkp : f.kp = true) (hsh : f.shift = none) {cells : Fin 9 → E}
    {z : K} {P : HashSig.PublicParameter} {idx i j : ℕ}
    (h0 : cells 0 = E.ofLimbs z (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 0)))
    (h1 : cells 1 = E.ofLimbs (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 1))
      (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 2)))
    (h2 : cells 2 = ofK (K.ofBits idx)) (hidx : idx < 2 ^ 32) (hi : i < 256) (hj : j < 256)
    {imm : ℕ} (himm : imm = chainImm i j) :
    RowPrefix f cells (K.ofBits imm) (chainPre P idx i j) := by
  simp only [chainImm, Nat.reducePow] at himm
  have hpl : (HashSig.littleEndianBytes 18 P).length = 18 := by simp [HashSig.littleEndianBytes]
  refine ⟨length_chainPre P idx i j, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [lane3, lane4, hkp, hsh, ↓reduceIte]
  all_goals
    apply eq_of_bytes
    intro k hk
    rw [byteOf_leLane _ _ hk]
    interval_cases k <;>
      simp [h0, h1, h2, E.limb, ofK, chainPre, byteOf_leLane, byteOf_byteSwap,
        hpl, LeanXmss.addressBytes, LeanXmss.addressFields,
        HashSig.bigEndianBytes, byteOf_ofNat', lane_ofBits] <;>
      (apply UInt8.toNat_inj.mp
       simp only [UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
         Nat.shiftRight_eq_div_pow, UInt8.toNat_ofBitVec, UInt8.toNat_zero, Nat.reducePow,
         Nat.pow_zero]
       omega)

/-! ## A chain row's cells -/

theorem word_zero_zero : word 0 0 = 0 := rfl

/-- The message words of every chain row. -/
theorem chainMsgs_eval (ρ : XName → E) : chainMsgs.map (Tm.eval ρ) =
    [ρ (.c 0), ρ (.c 1), ρ (.his 0), word 0 0, word 65536 0, word 0 0, word 0 0, word 0 0,
      word 0 (2 ^ 63)] := rfl

/-- **A chain row's cells**: `P`'s, the key's, and the tail of a chain step. -/
theorem chain_cells {f : KeccakFlags} (hd : f.dig = false) (hl : f.nodeL = false) (ρ : XName → E) :
    cellsOf f (chainMsgs.map (Tm.eval ρ)) 0 = ρ (.c 0) ∧ cellsOf f (chainMsgs.map (Tm.eval ρ)) 1 = ρ (.c 1) ∧
      cellsOf f (chainMsgs.map (Tm.eval ρ)) 2 = ρ (.his 0) ∧
      OddTail (cellsOf f (chainMsgs.map (Tm.eval ρ))) (2 ^ 16) 0 := by
  rw [chainMsgs_eval]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [cellsOf, cells9, KeccakFlagBits.skips, hd, hl] <;> first | rfl | (intros; rfl)

/-! ## A chain row's output -/

/-- **A chain row's output value is the step's hash**: the 18 bytes of `Th(P, (CHAIN, idx, i, j),
payload)`. -/
theorem chain_value {P : HashSig.PublicParameter} {idx i j : ℕ} {payload : List UInt8}
    (hlen : payload.length = 18) :
    outputValue (keccakF1600 (xorRate zeroState (padBlock (chainPre P idx i j ++ payload)))) =
      HashSig.littleEndianBytes 18
        (Id.run (LeanXmss.th (m := Id) keccakF1600 P (LeanXmss.addressFields 0 idx i j) payload)) := by
  rw [le18_th _ _ _ (by simp [LeanXmss.thInput, HashSig.hasherInput, HashSig.littleEndianBytes,
    LeanXmss.addressBytes, HashSig.bigEndianBytes, hlen])]
  rfl

variable {P : HashSig.PublicParameter} {z : K} {ρ : XName → E} {idx : ℕ}

/-- The hypotheses on `P`'s cells and the key's cell. -/
structure ChainCells (ρ : XName → E) (z : K) (P : HashSig.PublicParameter) (idx : ℕ) : Prop where
  c0 : ρ (.c 0) = E.ofLimbs z (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 0))
  c1 : ρ (.c 1) = E.ofLimbs (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 1))
    (K.ofLane (littleEndianLane (HashSig.littleEndianBytes 18 P) 2))
  his : ρ (.his 0) = ofK (K.ofBits idx)
  lt : idx < 2 ^ 32

theorem ChainCells.key (hc : ChainCells ρ z P idx) : idx < LeanXmss.lifetime := by
  unfold LeanXmss.lifetime LeanXmss.logLifetime; exact hc.lt

/-! ## A chain over any prefix -/

/-- **Chain `i`'s rows read the prefixes `pre j`**: the cells of a chain row (no `dig`, no `nodeL`,
under `kp` and no shift) with step `j`'s immediate. -/
def ChainPre (ρ : XName → E) (i : ℕ) (pre : ℕ → List UInt8) : Prop :=
  ∀ f : KeccakFlags, f.kp = true → f.shift = none → f.dig = false → f.nodeL = false → ∀ j < 3,
    RowPrefix f (cellsOf f (chainMsgs.map (Tm.eval ρ))) (K.ofBits (chainImm i j)) (pre j)

/-- One step over the 40-byte prefix `pre`: the output value of the padded block `pre ‖ x`. -/
def kstep (pre x : List UInt8) : List UInt8 :=
  outputValue (keccakF1600 (xorRate zeroState (padBlock (pre ++ x))))

/-- A chain from digit `d`: the steps `d` to `2` over the prefixes `pre j`. -/
def kWalk (pre : ℕ → List UInt8) : ℕ → List UInt8 → List UInt8
  | 0, v => kstep (pre 2) (kstep (pre 1) (kstep (pre 0) v))
  | 1, v => kstep (pre 2) (kstep (pre 1) v)
  | 2, v => kstep (pre 2) v
  | _, v => v

/-- leanXMSS's chain rows read `P` and the chain step's address. -/
theorem ChainCells.pre (hc : ChainCells ρ z P idx) {i : ℕ} (hi : i < 72) :
    ChainPre ρ i (chainPre P idx i) := by
  intro f hk hs hd hl j hj
  obtain ⟨e0, e1, e2, -⟩ := chain_cells hd hl ρ
  exact chain_rowPrefix hk hs (e0.trans hc.c0) (e1.trans hc.c1) (e2.trans hc.his) hc.lt (by omega)
    (by omega) rfl

/-- **A `start` row's input** is the padded block of the prefix and the hinted value. -/
theorem start_inputG {f : KeccakFlags} (hst : f.start = true) (hkp : f.kp = true) (hsh : f.shift = none)
    (hd : f.dig = false) (hl : f.nodeL = false) {i : ℕ} {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre)
    {j : ℕ} (hj : j < 3) {prev : KeccakState} {v : List UInt8} (hv : v.length = 18) {input : KeccakState}
    (hin : keccakInput f (cellsOf f (chainMsgs.map (Tm.eval ρ))) (K.ofBits (chainImm i j)) prev v =
      some input) :
    input = xorRate zeroState (padBlock (pre j ++ v)) := by
  rw [keccakInput_start hst (hpre f hkp hsh hd hl j hj) (chain_cells hd hl ρ).2.2.2 prev hv] at hin
  exact (Option.some.inj hin).symm

/-- **A `chain` row's input** is the padded block of the prefix and the previous output's value. -/
theorem chain_inputG {f : KeccakFlags} (hch : f.chain = true) (he : f.enc = false) (hkp : f.kp = true)
    (hsh : f.shift = none) (hd : f.dig = false) (hl : f.nodeL = false) {i : ℕ} {pre : ℕ → List UInt8}
    (hpre : ChainPre ρ i pre) {j : ℕ} (hj : j < 3) {prev : KeccakState} {v : List UInt8}
    {input : KeccakState}
    (hin : keccakInput f (cellsOf f (chainMsgs.map (Tm.eval ρ))) (K.ofBits (chainImm i j)) prev v =
      some input) :
    input = xorRate zeroState (padBlock (pre j ++ outputValue prev)) := by
  rw [keccakInput_chain hch he (hpre f hkp hsh hd hl j hj) (chain_cells hd hl ρ).2.2.2 prev v] at hin
  exact (Option.some.inj hin).symm

/-- A stream write's row: the two written cells' window is its output's value. -/
theorem keccakAt_sw_out {rd : Reader} {p imm : ℕ} {msgs outs : List E} {tok : E} {f : KeccakFlags}
    {c : Fin 8} (h : KeccakAt rd p msgs tok outs imm f) (hsw : f.sw = some c) :
    streamWindow c (outs.getD 0 0) (outs.getD 1 0) = outputValue (rd.out p) := by
  have h3 := h.2.2.1
  rw [hsw] at h3
  exact h3.2

/-- A `keccak` command at a table reader holds at some row. -/
theorem keccak_at {rd : Reader} (hfree : rd.free = false) {msgs : List (Tm XName)} {tok : Tm XName}
    {outs : List (Tm XName)} {imm : ℕ} {f : KeccakFlags} (h : (Cmd.keccak msgs tok outs imm f).Sat rd ρ) :
    ∃ p, p < rd.rows ∧ KeccakAt rd p (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm f := by
  obtain ⟨-, -, h | h⟩ := h
  · rw [hfree] at h; cases h
  · exact h

/-- One step of a chain: `Th(P, (CHAIN, idx, i, j), x)`'s bytes. -/
noncomputable def chainStep (P : HashSig.PublicParameter) (idx i j : ℕ) (x : HashSig.Digest) : HashSig.Digest :=
  Id.run (LeanXmss.th (m := Id) keccakF1600 P (LeanXmss.addressFields 0 idx i j) (HashSig.littleEndianBytes 18 x))

theorem le18_le18 {v : List UInt8} (hv : v.length = 18) :
    HashSig.littleEndianBytes 18 (HashSig.ofLittleEndianBytes 18 v) = v :=
  HashSig.littleEndianBytes_ofLittleEndianBytes hv

theorem length_le18_value (x : HashSig.Digest) : (HashSig.littleEndianBytes 18 x).length = 18 := by
  simp [HashSig.littleEndianBytes]


/-- **A recovered chain, step by step**: from digit `d`, the steps `d` to `2`. -/
theorem recoverChain_steps (P : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (i : LeanXmss.ChainIndex) (x : HashSig.Digest) :
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨0, by decide⟩ x) =
      chainStep P key i 2 (chainStep P key i 1 (chainStep P key i 0 x)) ∧
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨1, by decide⟩ x) =
      chainStep P key i 2 (chainStep P key i 1 x) ∧
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨2, by decide⟩ x) =
      chainStep P key i 2 x ∧
    Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P key i ⟨3, by decide⟩ x) = x := by
  refine ⟨rfl, rfl, rfl, rfl⟩

section Chain

local macro "flg" : tactic =>
  `(tactic| simp [KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.linked])

variable {rd : Reader}

/-- **Chain `i` at digit `2`**: its `start` row writes the step of the value into the stream. -/
theorem chain2_soundG {i : ℕ} {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre) {g k t : ℕ}
    {v : List UInt8} (hv : v.length = 18)
    (hfit : CmdFits rd ρ ((lxChain g k t i 2).headD (.eq (kc 0) (kc 0))) v) :
    xEnd ρ i = kWalk pre 2 v := by
  simp only [lxChain, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, List.headD_cons, CmdFits] at hfit
  obtain ⟨p, -, hK, input, hin, hout⟩ := hfit
  have e := start_inputG (by flg) (by flg) (by flg) (by flg) (by flg) hpre (j := 2) (by decide) hv hin
  have hsw := keccakAt_sw_out hK (c := ⟨i % 8, Nat.mod_lt _ (by decide)⟩) (by flg)
  rw [hout, e] at hsw
  exact hsw

/-- **Chain `i` at digit `1`**: the `start` row, then one `chain` row writing the end. -/
theorem chain1_soundG (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {i : ℕ}
    {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre) {g k t : ℕ}
    (hs : Cmd.SatList rd ρ (lxChain g k t i 1)) {v : List UInt8} (hv : v.length = 18)
    (hfit : CmdFits rd ρ ((lxChain g k t i 1).headD (.eq (kc 0) (kc 0))) v) :
    xEnd ρ i = kWalk pre 1 v := by
  simp only [lxChain, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
    List.headD_cons, CmdFits] at hfit
  simp only [lxChain, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
    show List.range' (1 + 1) (2 - 1) = [2] from rfl, List.map_cons, List.map_nil,
    Cmd.satList_cons] at hs
  obtain ⟨p0, hp0, hK0, input0, hin0, hout0⟩ := hfit
  have e0 := start_inputG (by flg) (by flg) (by flg) (by flg) (by flg) hpre (j := 1) (by decide) hv hin0
  have ht0 := KeccakAt.tokenOf_more hp0 hK0 (by flg)
  obtain ⟨p1, hp1, hK1⟩ := keccak_at hfree hs.2.1
  obtain ⟨v1, input1, hin1, hout1⟩ := KeccakAt.out_of_tokenOf hrows hp1 hK1 (by flg) ht0
  have e1 := chain_inputG (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) hpre (j := 2)
    (by decide) hin1
  have hsw := keccakAt_sw_out hK1 (c := ⟨i % 8, Nat.mod_lt _ (by decide)⟩) (by flg)
  rw [hout1, e1, hout0, e0] at hsw
  exact hsw

/-- **Chain `i` at digit `0`**: the `start` row, then two `chain` rows. -/
theorem chain0_soundG (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {i : ℕ}
    {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre) {g k t : ℕ}
    (hs : Cmd.SatList rd ρ (lxChain g k t i 0)) {v : List UInt8} (hv : v.length = 18)
    (hfit : CmdFits rd ρ ((lxChain g k t i 0).headD (.eq (kc 0) (kc 0))) v) :
    xEnd ρ i = kWalk pre 0 v := by
  simp only [lxChain, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte,
    List.headD_cons, CmdFits] at hfit
  simp only [lxChain, show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte,
    show List.range' (0 + 1) (2 - 0) = [1, 2] from rfl, List.map_cons, List.map_nil,
    Cmd.satList_cons, show (1 : ℕ) ≠ 2 by decide] at hs
  obtain ⟨p0, hp0, hK0, input0, hin0, hout0⟩ := hfit
  have e0 := start_inputG (by flg) (by flg) (by flg) (by flg) (by flg) hpre (j := 0) (by decide) hv hin0
  have ht0 := KeccakAt.tokenOf_more hp0 hK0 (by flg)
  obtain ⟨p1, hp1, hK1⟩ := keccak_at hfree hs.2.1
  obtain ⟨v1, input1, hin1, hout1⟩ := KeccakAt.out_of_tokenOf hrows hp1 hK1 (by flg) (by simpa using ht0)
  have e1 := chain_inputG (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) hpre (j := 1)
    (by decide) hin1
  have ht1 := KeccakAt.tokenOf_more hp1 hK1 (by flg)
  obtain ⟨p2, hp2, hK2⟩ := keccak_at hfree hs.2.2.1
  obtain ⟨v2, input2, hin2, hout2⟩ := KeccakAt.out_of_tokenOf hrows hp2 hK2 (by flg) (by simpa using ht1)
  have e2 := chain_inputG (by flg) (by flg) (by flg) (by flg) (by flg) (by flg) hpre (j := 2)
    (by decide) hin2
  have hsw := keccakAt_sw_out hK2 (c := ⟨i % 8, Nat.mod_lt _ (by decide)⟩) (by flg)
  rw [hout2, e2, hout1, e1, hout0, e0] at hsw
  exact hsw

/-- **Chain `i`'s end is the walk of its value over any prefix**: the hinted value below digit `3`,
the stream's window at it. -/
theorem chain_soundG (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {i : ℕ}
    {pre : ℕ → List UInt8} (hpre : ChainPre ρ i pre) {g k t d : ℕ} (hd : d < 4)
    (hs : Cmd.SatList rd ρ (lxChain g k t i d)) {v : List UInt8} (hv : v.length = 18)
    (hfit : d ≠ 3 → CmdFits rd ρ ((lxChain g k t i d).headD (.eq (kc 0) (kc 0))) v) :
    xEnd ρ i = kWalk pre d (if d = 3 then xEnd ρ i else v) := by
  interval_cases d
  · exact chain0_soundG hfree hrows hpre hs hv (hfit (by decide))
  · exact chain1_soundG hfree hrows hpre hs hv (hfit (by decide))
  · exact chain2_soundG hpre hv (hfit (by decide))
  · rfl

theorem length_streamWindow (c : Fin 8) (a b : E) : (streamWindow c a b).length = 18 := by
  have := c.isLt
  simp [streamWindow, E.toBytes, K.toBytes, length_wordBytes]
  omega

/-- **A walk of steps that commute with an encoding.** -/
theorem kWalk_enc {X : Type} {pre : ℕ → List UInt8} (enc : X → List UInt8) (F : ℕ → X → X)
    (h : ∀ j x, kstep (pre j) (enc x) = enc (F j x)) (x : X) :
    kWalk pre 0 (enc x) = enc (F 2 (F 1 (F 0 x))) ∧ kWalk pre 1 (enc x) = enc (F 2 (F 1 x)) ∧
      kWalk pre 2 (enc x) = enc (F 2 x) ∧ kWalk pre 3 (enc x) = enc x := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp only [kWalk, h]

/-- A leanXMSS chain step over its prefix: `chainStep`'s bytes. -/
theorem kstep_chainPre (P : HashSig.PublicParameter) (idx i j : ℕ) (x : BitVec (8 * 18)) :
    kstep (chainPre P idx i j) (HashSig.littleEndianBytes 18 x) =
      HashSig.littleEndianBytes 18 (chainStep P idx i j x) :=
  chain_value (length_le18_value x)

/-- **Chain `i`'s end is the chain recovered from its value**: the hinted value below digit `3`,
the stream's window at it. -/
theorem chain_sound (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (hc : ChainCells ρ z P idx)
    {g k t i d : ℕ} (hi : i < 72) (hd : d < 4) (hs : Cmd.SatList rd ρ (lxChain g k t i d))
    {v : List UInt8} (hv : v.length = 18)
    (hfit : d ≠ 3 → CmdFits rd ρ ((lxChain g k t i d).headD (.eq (kc 0) (kc 0))) v) :
    xEnd ρ i = HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.recoverChain (m := Id)
      keccakF1600 P ⟨idx, hc.key⟩
      ⟨i, by unfold LeanXmss.chainCount; omega⟩ ⟨d, hd⟩
      (HashSig.ofLittleEndianBytes 18 (if d = 3 then xEnd ρ i else v)))) := by
  have hu : (if d = 3 then xEnd ρ i else v).length = 18 := by
    split
    · exact length_xEnd ρ i
    · exact hv
  refine (chain_soundG hfree hrows (hc.pre hi) hd hs hv hfit).trans ?_
  generalize (if d = 3 then xEnd ρ i else v) = u at hu
  have hst := recoverChain_steps P ⟨idx, hc.key⟩ ⟨i, by unfold LeanXmss.chainCount; omega⟩
    (HashSig.ofLittleEndianBytes 18 u)
  conv_lhs => rw [← le18_le18 hu]
  have hw := kWalk_enc (HashSig.littleEndianBytes 18) (chainStep P idx i) (kstep_chainPre P idx i)
    (HashSig.ofLittleEndianBytes 18 u)
  interval_cases d
  · exact hw.1.trans (congrArg _ hst.1.symm)
  · exact hw.2.1.trans (congrArg _ hst.2.1.symm)
  · exact hw.2.2.1.trans (congrArg _ hst.2.2.1.symm)
  · exact congrArg (HashSig.littleEndianBytes 18) hst.2.2.2.symm

end Chain

/-! ## A digit group -/

section Group

variable {rd : Reader}

/-- **A group's dispatch takes the arm of its byte**: below `256`, the word its power. -/
theorem group_arm {g : ℕ}
    (h : Cmd.SatList rd ρ [.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))]) :
    xArm ρ g < 256 ∧ ρ (.grp g) = ofK (addressOfIndex (xArm ρ g)) ∧
      Cmd.SatList rd ρ (lxGroup g (xArm ρ g)) := by
  obtain ⟨⟨i, hi, e, hs⟩, -⟩ := (Cmd.satList_cons).mp h |>.imp_left (Cmd.satArms_iff 0 _).mp
  simp only [List.length_map, List.length_range] at hi
  simp only [Tm.eval, Nat.zero_add] at e
  have hk : xArm ρ g = i := logG_eq hi (by norm_num) e
  rw [hk]
  refine ⟨hi, e, ?_⟩
  simpa using hs

/-- `g^s` for a digit sum `s ≤ 12`, as the guest writes `powers[s]`. -/
theorem word_pow (s : ℕ) (hs : s ≤ 12) : word (2 ^ s) 0 = ofK (addressOfIndex s) := by
  interval_cases s <;> decide +kernel

/-- A group arm's commands: its four chains, its product and its encoding. -/
theorem group_eqs {g k : ℕ} (h : Cmd.SatList rd ρ (lxGroup g k)) :
    (∀ j < 4, Cmd.SatList rd ρ (lxChain g k (tokStart k j) (4 * g + j) (byteDigit k j))) ∧
      ρ (.prod g) = (prodTerm g k).eval ρ ∧ ρ (.enc g) = (encTerm g k).eval ρ := by
  simp only [lxGroup, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.Sat] at h
  exact ⟨fun j hj => h.1 j (Nat.zero_le _) hj, h.2.1, h.2.2.1⟩

/-- The target sum in the exponent. -/
theorem xTargetW_eq_addr : xTargetW = ofK (addressOfIndex 147) := by decide +kernel

/-- **The products**: after group `g`, `g` to the digit sums of the groups so far. -/
theorem prod_eval (hp : ∀ g < 18, ρ (.prod g) = (prodTerm g (xArm ρ g)).eval ρ) :
    ∀ g < 18, ρ (.prod g) =
      ofK (addressOfIndex ((Finset.range (g + 1)).sum fun g' => digitSum4 (xArm ρ g'))) := by
  intro g hg
  induction g with
  | zero =>
    rw [hp 0 (by omega)]
    simp only [prodTerm, ↓reduceIte, Tm.eval]
    exact word_pow _ (digitSum4_le _)
  | succ g ih =>
    rw [hp (g + 1) hg]
    simp only [prodTerm, Nat.add_one_ne_zero, ↓reduceIte, Tm.eval, Nat.add_sub_cancel]
    rw [ih (by omega), word_pow _ (digitSum4_le _), ← ofK_mul, ← pow_add,
      Finset.sum_range_succ _ (g + 1)]

/-- **The digits sum to the target `T`**, from the last product, `g^T` the word `W`. -/
theorem digit_sumG {W : E} {T : ℕ} (hW : W = ofK (addressOfIndex T)) (hT : T ≤ 2 ^ 20)
    (hp : ∀ g < 18, ρ (.prod g) = (prodTerm g (xArm ρ g)).eval ρ) (ht : ρ (.prod 17) = W) :
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = T := by
  have h := (prod_eval hp 17 (by norm_num)).symm.trans (ht.trans hW)
  have hle : (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) ≤ 18 * 12 := by
    calc (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) ≤ (Finset.range 18).sum (fun _ => 12) :=
          Finset.sum_le_sum fun g _ => digitSum4_le _
      _ = 18 * 12 := by simp
  exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
    (ofK_injective h)

/-- **The digits sum to leanXMSS's target.** -/
theorem digit_sum (hp : ∀ g < 18, ρ (.prod g) = (prodTerm g (xArm ρ g)).eval ρ)
    (ht : ρ (.prod 17) = xTargetW) :
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = 147 :=
  digit_sumG xTargetW_eq_addr (by norm_num) hp ht

theorem lane_kadd (a b : K) : (a + b).lane = a.lane ^^^ b.lane := rfl

/-- Byte `j` of a byte `v` placed at byte `m`. -/
theorem byte_place {v m j : ℕ} (hv : v < 256) (hm : m < 8) (hj : j < 8) :
    byteOf (UInt64.ofNat (v * 2 ^ (8 * m))) j = if j = m then UInt8.ofNat v else 0 := by
  rw [byteOf_ofNat' _ hj]
  apply UInt8.toNat_inj.mp
  interval_cases m <;> interval_cases j <;> simp <;> omega

/-- The bytes of a group's encoding constant. -/
theorem byteOf_encConst {g v j : ℕ} (hv : v < 256) (hj : j < 8) :
    byteOf ((encConst g v).limb 0).lane j = (if g % 16 < 8 ∧ j = g % 16 then UInt8.ofNat v else 0) ∧
      byteOf ((encConst g v).limb 1).lane j =
        (if 8 ≤ g % 16 ∧ j = g % 16 - 8 then UInt8.ofNat v else 0) := by
  have hm := Nat.mod_lt g (show 0 < 16 by decide)
  have hz : byteOf (UInt64.ofNat 0) j = 0 := by rw [byteOf_ofNat' _ hj, Nat.zero_div]; rfl
  unfold encConst
  by_cases h : g % 16 < 8
  · rw [ite_eq_left h]
    refine ⟨?_, ?_⟩
    · simp only [word, E.limb, Fin.isValue, ↓reduceIte, lane_ofBits]
      rw [byte_place hv h hj]
      by_cases e : j = g % 16 <;> simp [e, h]
    · simp only [word, E.limb, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, lane_ofBits, hz]
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    refine ⟨?_, ?_⟩
    · simp only [word, E.limb, Fin.isValue, ↓reduceIte, lane_ofBits, hz]
      rw [ite_eq_right (by omega)]
    · simp only [word, E.limb, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, lane_ofBits]
      rw [byte_place hv (by omega) hj]
      by_cases e : j = g % 16 - 8 <;> simp [e]; omega

theorem encConst_zero (g : ℕ) : encConst g 0 = 0 := by
  unfold encConst; split <;> simp [word] <;> rfl

/-- A group's encoding past the cell's first: the previous one plus its constant. -/
theorem encTerm_step {g v : ℕ} (h0 : g ≠ 0) (h16 : g ≠ 16) :
    (encTerm g v).eval ρ = ρ (.enc (g - 1)) + encConst g v := by
  unfold encTerm
  rw [ite_eq_right (by omega)]
  by_cases hv : v = 0
  · subst hv; rw [ite_eq_left rfl, encConst_zero, add_zero]; rfl
  · rw [ite_eq_right hv]; rfl

/-- **The low cell's encoding**: after group `g < 16`, byte `j` of the cell is group `j`'s byte for
`j ≤ g`, zero past it. -/
theorem enc_low (henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) : ∀ g < 16, ∀ j < 8,
      byteOf ((ρ (.enc g)).limb 0).lane j = (if j ≤ g then UInt8.ofNat (xArm ρ j) else 0) ∧
      byteOf ((ρ (.enc g)).limb 1).lane j = (if 8 + j ≤ g then UInt8.ofNat (xArm ρ (8 + j)) else 0) := by
  intro g hg
  induction g with
  | zero =>
    intro j hj
    rw [henc 0 (by omega)]
    simp only [encTerm, true_or, ↓reduceIte, Tm.eval]
    obtain ⟨e0, e1⟩ := byteOf_encConst (g := 0) (hk 0 (by omega)) hj
    rw [e0, e1]
    constructor
    · by_cases e : j = 0 <;> simp [e]
    · simp
  | succ g ih =>
    intro j hj
    rw [henc (g + 1) (by omega), encTerm_step (by omega) (by omega), Nat.add_sub_cancel, limb_add,
      limb_add, lane_kadd, lane_kadd, byteOf_xor, byteOf_xor]
    obtain ⟨i0, i1⟩ := ih (by omega) j hj
    obtain ⟨e0, e1⟩ := byteOf_encConst (g := g + 1) (hk (g + 1) (by omega)) hj
    rw [i0, i1, e0, e1, Nat.mod_eq_of_lt (show g + 1 < 16 by omega)]
    constructor
    · by_cases a : j ≤ g
      · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left (by omega), UInt8.xor_zero]
      · by_cases b : j = g + 1
        · subst b; rw [ite_eq_right a, ite_eq_left ⟨by omega, rfl⟩, ite_eq_left le_rfl, UInt8.zero_xor]
        · rw [ite_eq_right a, ite_eq_right (by omega), ite_eq_right (by omega), UInt8.xor_zero]
    · by_cases a : 8 + j ≤ g
      · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left (by omega), UInt8.xor_zero]
      · by_cases b : 8 + j = g + 1
        · rw [ite_eq_right a, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left (by omega), UInt8.zero_xor,
            show g + 1 = 8 + j by omega]
        · rw [ite_eq_right a, ite_eq_right (by omega), ite_eq_right (by omega), UInt8.xor_zero]

/-- **The high cell's encoding**: groups `16` and `17`'s bytes at bytes `0` and `1`. -/
theorem enc_high (henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) : ∀ j < 8,
      byteOf ((ρ (.enc 17)).limb 0).lane j = (if j = 0 then UInt8.ofNat (xArm ρ 16)
        else if j = 1 then UInt8.ofNat (xArm ρ 17) else 0) := by
  intro j hj
  rw [henc 17 (by omega), encTerm_step (by omega) (by omega), henc 16 (by omega), limb_add, lane_kadd,
    byteOf_xor]
  have e16 : (encTerm 16 (xArm ρ 16)).eval ρ = encConst 16 (xArm ρ 16) := by
    simp [encTerm, Tm.eval]
  rw [e16]
  rw [(byteOf_encConst (g := 16) (hk 16 (by omega)) hj).1, (byteOf_encConst (g := 17) (hk 17 (by omega)) hj).1]
  by_cases e0 : j = 0
  · subst e0; simp
  · by_cases e1 : j = 1
    · subst e1; simp
    · simp [e0, e1]

/-- **The digest's 18 bytes are the groups' bytes**, from `digest[0] = encoded_lo` and
`digest[1] = encoded_hi`. -/
theorem digest_bytes (henc : ∀ g < 18, ρ (.enc g) = (encTerm g (xArm ρ g)).eval ρ)
    (hk : ∀ g < 18, xArm ρ g < 256) (hd0 : ρ (.dig 0) = ρ (.enc 15)) (hd1 : ρ (.dig 1) = ρ (.enc 17)) :
    (ρ (.dig 0)).toBytes ++ (ρ (.dig 1)).toBytes.take 2 =
      (List.range 18).map fun g => UInt8.ofNat (xArm ρ g) := by
  have hl := fun j (hj : j < 8) => (enc_low henc hk 15 (by omega) j hj).1
  have hh := fun j (hj : j < 8) => (enc_low henc hk 15 (by omega) j hj).2
  have hx := enc_high henc hk
  rw [hd0, hd1]
  simp only [E.toBytes, K.toBytes, wordBytes_eq_map, List.range_succ, List.range_zero, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero]
  simp [hl, hh, hx]

end Group

/-! ## The codeword -/

theorem xDigit_lt (ρ : XName → E) (i : ℕ) : xDigit ρ i < HashSig.chainLength :=
  byteDigit_lt _ _

/-- **`verify_lean_xmss`'s one-time signature**: each group's dispatch takes the arm of its byte,
the digest's 18 bytes are the groups' bytes, the digits sum to the target, and each chain's end
(the stream's window) is the chain recovered from its value: the hinted value fitting its row
below digit `3`, the window itself at it. -/
theorem xGroups_sound {rd : Reader} (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hc : ChainCells ρ z P idx) (hs : Cmd.SatList rd ρ xGroups) {vals : XSlot → List UInt8}
    (hlen : ∀ s, (vals s).length = 18)
    (hfit : ∀ i < LeanXmss.chainCount, xDigit ρ i ≠ 3 → CmdFits rd ρ (xChainCmd ρ i) (vals (.chain i))) :
    (∀ g < 18, xArm ρ g < 256 ∧ ρ (.grp g) = ofK (addressOfIndex (xArm ρ g))) ∧
    (ρ (.dig 0)).toBytes ++ (ρ (.dig 1)).toBytes.take 2 =
      (List.range 18).map (fun g => UInt8.ofNat (xArm ρ g)) ∧
    (Finset.range 18).sum (fun g => digitSum4 (xArm ρ g)) = 147 ∧
    ∀ (i : ℕ) (hi : i < LeanXmss.chainCount), xEnd ρ i = HashSig.littleEndianBytes 18
      (Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 P ⟨idx, hc.key⟩ ⟨i, hi⟩
        ⟨xDigit ρ i, xDigit_lt ρ i⟩
        (HashSig.ofLittleEndianBytes 18 (if xDigit ρ i = 3 then xEnd ρ i else vals (.chain i))))) := by
  simp only [xGroups, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.Sat, Tm.eval,
    Cmd.satList_nil, and_true] at hs
  obtain ⟨hg, hd0, hd1, ht⟩ := hs
  have harm := fun g (h : g < 18) => group_arm (rd := rd) (ρ := ρ) (g := g) ⟨hg g (Nat.zero_le _) h, trivial⟩
  have heqs := fun g (h : g < 18) => group_eqs (harm g h).2.2
  have hk := fun g (h : g < 18) => (harm g h).1
  refine ⟨fun g h => ⟨(harm g h).1, (harm g h).2.1⟩,
    digest_bytes (fun g h => (heqs g h).2.2) hk hd0 hd1,
    digit_sum (fun g h => (heqs g h).2.1) ht, fun i hi => ?_⟩
  have hi' : i < 72 := hi
  have hg4 : i / 4 < 18 := by omega
  have hch := (heqs (i / 4) hg4).1 (i % 4) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at hch
  exact chain_sound hfree hrows hc hi' (byteDigit_lt _ _) hch (hlen _) (hfit i hi)


end
end LeanVM.Guest.B1.Sig
