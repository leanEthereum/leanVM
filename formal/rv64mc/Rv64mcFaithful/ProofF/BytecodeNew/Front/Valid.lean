/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Valid

  **The validation loop** of `Bytecode::new` (labels 87 to 235: `is_valid_encoding_of_a_leanisa_program`'s
  `(0..n).all(instruction)`, inlined): from the head (label 87, `VI` after `j` instructions) one instruction checked
  (`body_ok`): its slots read through the frame (`slot_eq`), slots 0 to 2 zero, the opcode slot one-hot, its operands'
  shape, as the legacy `IsValidEncoding.machineOk` tests them (`instr_eq`); a failing test reaches `Err` (label 236,
  `VErr`, the Model's `validEncodingRust` false by `valid_false`), a passing one the counters' step (label 220,
  `VNext`). Every bounds check (an index `s n + j` against `len = 16 n`, a count down to zero) is refuted: the
  panic stubs (labels 825 to 950) are never reached. `next_ok` steps the counters (labels 220 to 234): to the head
  with `j + 1`, or after the last instruction to the IV (label 255, `VOk`, `validEncodingRust` true by `valid_true`).
  `loop_ok` is the induction over the instructions left.

  ## Main definitions

  * `VNext`

  ## Main results

  * `valid_false`, `valid_true`, `slot_eq`, `body_ok`, `next_ok`, `loop_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Front.Defs

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew
open Rv64mc.Model
open Rv64mc.Proof.Bytecode.IsValidEncoding (instr_eq machineOk valid_eq)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **One failing instruction makes the words invalid.** -/
theorem valid_false {ws : List Word} {n j : Nat} (hn : ws.length = 16 * n) (hj : j < n)
    (h : instructionOkRust ws n j = false) : validEncodingRust ws = false := by
  have hN : ws.length / 16 = n := by omega
  rw [valid_eq, hN, Bool.and_eq_false_iff]
  exact Or.inr (List.all_eq_false.mpr ⟨j, List.mem_range.mpr hj, by rw [h]; decide⟩)

/-- **Every instruction passing, on a length of `16 n` words with `n` a power of two, makes the words valid.** -/
theorem valid_true {ws : List Word} {n : Nat} (hn : ws.length = 16 * n) (hp : n.isPowerOfTwo)
    (hb : ws.length < 17179869200) (h : ∀ pc < n, instructionOkRust ws n pc = true) :
    validEncodingRust ws = true := by
  have hN : ws.length / 16 = n := by omega
  rw [valid_eq, hN, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨hp, by omega, hb⟩, fun pc hpc => h pc (List.mem_range.mp hpc)⟩

/-- A small number's word. -/
theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- An address `base + c + d` as a number. -/
theorem addr3 {base : Word} {c d : Nat} (h : base.toNat + c + d < 2 ^ 64) :
    (base + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat = base.toNat + c + d := by
  rw [toNat_off (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]

/-- **Slot `s` of instruction `j`**, read through the frame. -/
theorem slot_eq {env : EnvH} {sp base : Word} {ws : List Word} {n j : Nat} {M0 M : MachineState}
    (hV : VFrame env sp M0 M) (hW : WordsIn env sp M0 base ws) (hn : ws.length = 16 * n) (hj : j < n) (s : Nat)
    (hs : s < 16) {a : Word} (ha : a.toNat = base.toNat + 8 * (s * n + j)) : M.getMem a = slotRust ws n j s := by
  have hk := slot_lt hj hs
  rw [vload hV hW (s * n + j) (by omega) ha, slotRust, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- A word of the input `c + d` bytes in is in a window. -/
theorem win_add {env : EnvH} {sp base : Word} {ws : List Word} {M0 : MachineState} (hW : WordsIn env sp M0 base ws)
    {c d : Nat} (h8 : (c + d) % 8 = 0) (hcd : c + d + 8 ≤ 8 * ws.length) :
    inWindow (base + BitVec.ofNat 64 c + BitVec.ofNat 64 d) 8 = true := by
  have hfit := hW.fit
  have e : base + BitVec.ofNat 64 c + BitVec.ofNat 64 d = base + BitVec.ofNat 64 (8 * ((c + d) / 8)) :=
    BitVec.eq_of_toNat_eq (by rw [addr3 (by omega), toNat_off (by omega)]; omega)
  rw [e]
  exact hW.win _ (by omega)

/-- **The state at the counters' step** (label 220): `VI` and instruction `j` valid. -/
def VNext (env : EnvH) (sp res base : Word) (ws : List Word) (n : Nat) (M0 : MachineState) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  VI env sp res base ws n M0 j R M ∧ instructionOkRust ws n j = true

-- measured 1069k (`#count_heartbeats`, `Elab.async false`): one executor run over one instruction's checks
set_option maxHeartbeats 1600000 in
set_option rv_sym.heap true in
/-- **One instruction checked** (labels 87 to 219, 235): to `Err` (label 236) where it fails, else to the counters'
step (label 220); no bounds check fails. -/
theorem body_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base : Word} {ws : List Word} {n : Nat} {M0 : MachineState} {j : Nat}
    (herr : ∀ R M, VErr env sp res ws M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, VNext env sp res base ws n M0 j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 440, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VI env sp res base ws n M0 j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hn, hj, hR, hS, hok, hV, hW, hlen, hsp, hsp16, hpow, hWin, hsl⟩ := id hI
  simp only [VRegs] at hR
  simp only [VSlots] at hS
  obtain ⟨s58, s50, s40, s38, s30, s48, s28, s20, s18⟩ := hS
  have hfit := hW.fit
  have hal := hW.al
  have ld : ∀ s c, s < 16 → c = 8 * (s * n) →
      M.getMem (base + BitVec.ofNat 64 c + BitVec.ofNat 64 (8 * j)) = slotRust ws n j s := fun s c hs hc =>
    slot_eq hV hW hn hj s hs (by rw [addr3 (by have := slot_lt hj hs; omega)]; subst hc; ring)
  have l0 : M.getMem (base + BitVec.ofNat 64 (8 * j)) = slotRust ws n j 0 :=
    slot_eq hV hW hn hj 0 (by decide) (by rw [toNat_off (by omega)]; ring)
  rv_introT hR
  rv_symTH hp stop [440, 472, 1650, 1652, 1654, 1656, 1658, 1660, 1662, 1664, 1666, 1668, 1670, 1672, 1674, 1676,
    1678, 1680, 1682, 1684, 1686, 1688, 1690, 1692, 1694, 1696, 1698, 1700, 1702, 1704, 1706, 1708, 1710, 1712, 1714,
    1716, 1718, 1720, 1722, 1724, 1726, 1728, 1730, 1732, 1734, 1736, 1738, 1740, 1742, 1744, 1746, 1748, 1750, 1752,
    1754, 1756, 1758, 1760, 1762, 1764, 1766, 1768, 1770, 1772, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790,
    1792, 1794, 1796, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828,
    1830, 1832, 1834, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1850, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866,
    1868, 1870, 1872, 1874, 1876, 1878, 1880, 1882, 1884, 1886, 1888, 1890, 1892, 1894, 1896, 1898, 1900] with []
  all_goals try simp only [s58, s50, s40, s38, s30, s48]
  all_goals try first
    | exact win_add hW (by omega) (by omega)
    | (rw [addr3 (by omega)]; omega)
    | exact hW.win j (by omega)
    | (rw [toNat_off (by omega)]; omega)
  -- the panic stubs: every bounds check passes
  all_goals try (
    exfalso
    revert hc
    simp (disch := omega) only [← BitVec.toNat_inj, BitVec.le_def, toNat_ofNat_lt]
    omega)
  -- the slots as the Model's
  all_goals simp only [s58, s50, s40, s38, s30, s48] at *
  all_goals simp only [l0, ld 1 (8 * n) (by decide) (by omega), ld 2 (16 * n) (by decide) (by omega),
    ld 3 (24 * n) (by decide) (by omega), ld 7 (56 * n) (by decide) (by omega), ld 8 (64 * n) (by decide) (by omega),
    ld 9 (72 * n) (by decide) (by omega), ld 10 (80 * n) (by decide) (by omega),
    ld 11 (88 * n) (by decide) (by omega), ld 12 (96 * n) (by decide) (by omega),
    ld 13 (104 * n) (by decide) (by omega), ld 14 (112 * n) (by decide) (by omega),
    ld 15 (120 * n) (by decide) (by omega)] at *
  all_goals clear ld l0 s58 s50 s40 s38 s30 s48 s28 s20 s18 hp _hL hok hWin
  -- `Err`: the instruction fails
  all_goals try (
    have hbad : instructionOkRust ws n j = false := by
      clear herr hnext hV hW hI
      rw [instr_eq]
      simp_all [machineOk]
    exact herr _ _ ⟨valid_false hn hj hbad, rfl, rfl, hV⟩)
  -- the counters' step: the instruction passes
  all_goals
    have hgood : instructionOkRust ws n j = true := by
      clear herr hnext hV hW hI
      rw [instr_eq]
      simp_all [machineOk]
    exact hnext _ _ ⟨⟨hI.1, hI.2.1, by simp only [VRegs, Tactic.rf, and_self], hI.2.2.2⟩, hgood⟩

/-- A count down by one (`addi -1`), on literals only (no `toNat` of the constant). -/
theorem decr (x : Nat) : BitVec.ofNat 64 (x + 1) + 18446744073709551615#64 = BitVec.ofNat 64 x := by
  rw [← Rv64mc.Proof.Bytecode.StartsB.add_ofNat x 1, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

set_option rv_sym.heap true in
/-- **The counters' step** (labels 220 to 234): to the head with instruction `j + 1`, or after the last to the IV
(label 255) with the words valid. -/
theorem next_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base : Word} {ws : List Word} {n : Nat} {M0 : MachineState} {j : Nat}
    (hhead : j + 1 < n → ∀ R M, VI env sp res base ws n M0 (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, VOk env sp res base ws M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 510, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VNext env sp res base ws n M0 j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 440, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hgood⟩
  obtain ⟨hn, hj, hR, hS, hall, hV, hW, hlen, hsp, hsp16, hpow, hWin, hsl⟩ := id hI
  simp only [VRegs] at hR
  have hall' : ∀ pc < j + 1, instructionOkRust ws n pc = true := fun pc hpc => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hpc with h | h
    · exact hall pc h
    · rw [h]; exact hgood
  have h8N : 8 * n < 2 ^ 64 := by omega
  rw [show ws.length - n - j = (ws.length - n - (j + 1)) + 1 by omega,
    show ws.length - 2 * n - j = (ws.length - 2 * n - (j + 1)) + 1 by omega,
    show ws.length - 3 * n - j = (ws.length - 3 * n - (j + 1)) + 1 by omega] at hR
  rv_introT hR
  rv_symTH hp stop [174, 510] with []
  · have hjn : j + 1 ≠ n := fun e => hc ((Rv64mc.Proof.Bytecode.IsValidEncoding.exit_iff h8N hj).2 e.symm)
    refine hhead (by omega) _ _ ⟨hn, by omega, ?_, hS, hall', hV, hW, hlen, hsp, hsp16, hpow, hWin, hsl⟩
    simp only [VRegs, Tactic.rf, decr, Rv64mc.Proof.Bytecode.IsValidEncoding.step_off]
    simp only [Rv64mc.Proof.Bytecode.StartsB.add_ofNat, Nat.add_assoc, and_self]
  · -- the last instruction: the words valid
    have hjn : n = j + 1 := (Rv64mc.Proof.Bytecode.IsValidEncoding.exit_iff h8N hj).1 (by simpa using hc)
    subst hjn
    obtain ⟨-, -, -, -, -, -, s28, -⟩ := hS
    exact hok _ _ ⟨valid_true hn hpow hlen hall', rfl, rfl, rfl, rfl, rfl, s28, hV⟩

/-- **The validation loop** from instruction `j` with `k + 1` instructions left: to `Err` or to the IV. -/
theorem loop_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {sp res base : Word} {ws : List Word} {n : Nat} {M0 : MachineState}
    (herr : ∀ R M, VErr env sp res ws M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, VOk env sp res base ws M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 510, ret, top⟩ :: rest, R, M⟩) :
    ∀ k j R M, j + k + 1 = n → VI env sp res base ws n M0 j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro k
  induction k with
  | zero =>
    intro j R M hk
    exact body_ok hp hL herr (next_ok hp hL (fun h => absurd h (by omega)) hok) R M
  | succ k ih =>
    intro j R M hk
    exact body_ok hp hL herr (next_ok hp hL (fun _ R M => ih (j + 1) R M (by omega)) hok) R M

end Rv64mc.ProofF.BytecodeNew.Front
