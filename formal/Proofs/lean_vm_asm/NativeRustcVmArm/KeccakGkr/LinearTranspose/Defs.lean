module

public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Exec
public import NativeRustcVm.KeccakGkr.Transpose
import Mathlib.Tactic.IntervalCases

/-!
# `linear_transpose`: the body's context

The entry's arguments (`wA` the weights, `gA` `g`, `cA` the columns, `oA` the output), the regions
it writes (`wsR`) and reads (`rsR`), the prologue's slots, the body (`Body`: `Frame` of the
80-byte frame) and the registers holding the arguments (`Ctx`). What the loops fill, by linear
index (`gF`, `cF`, `oF`, after `NativeRustcVm.KeccakGkr.gW`, `colW`, `outW`). Reading the weights
(`w_at`) and `KECCAK_RHO` (`load_rho`).
-/

namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Parameters
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (gW colW outW weightsBytes)

@[expose] public section

/-- The weights `w`. -/
abbrev wA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
/-- `g`. -/
abbrev gA (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
/-- The columns. -/
abbrev cA (m0 : MachineData) : BitVec 64 := m0.regs.X2.toBitVec
/-- The output. -/
abbrev oA (m0 : MachineData) : BitVec 64 := m0.regs.X3.toBitVec

/-- The regions `linear_transpose` writes. -/
def wsR (m0 : MachineData) : List Region :=
  [⟨gA m0, weightsBytes⟩, ⟨cA m0, 7680⟩, ⟨oA m0, weightsBytes⟩]

/-- The regions it reads. -/
def rsR [Kraken.Labels] (m0 : MachineData) : List Region := [⟨wA m0, weightsBytes⟩, rhoRegion]

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(72, .X19), (64, .X20), (56, .X21), (48, .X22), (40, .X23), (32, .X24), (24, .X25), (16, .X26),
    (8, .X27), (0, .X30)]

/-- The body: the 80-byte frame. -/
abbrev Body (m0 st : MachineData) : Prop := Frame m0 80 linearTransposeStack slots (wsR m0) st

/-- `g`'s entry `i`. -/
def gF (ws : Array EW) (i : Nat) : EW := gW ws (i / 64) (i % 64)
/-- The columns' entry `i`. -/
def cF (ws : Array EW) (i : Nat) : EW := colW ws (i / 64) (i % 64)
/-- The output's entry `i`. -/
def oF (ws : Array EW) (i : Nat) : EW := outW ws (i / 64) (i % 64)

/-- **The body's context**: a body, the arguments in X19 to X22. -/
structure Ctx (m0 st : MachineData) : Prop where
  body : Body m0 st
  x19 : st.regs.X19 = m0.regs.X2
  x20 : st.regs.X20 = m0.regs.X3
  x21 : st.regs.X21 = m0.regs.X1
  x22 : st.regs.X22 = m0.regs.X0

end

public section

variable [Kraken.Labels] {ws : Array EW} {m0 st : MachineData}

omit [Kraken.Labels] in
/-- The callee-saved registers the prologue does not save. -/
theorem free_ok : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → r ∈ [XReg.X28, .X29] := by
  intro r hr hn
  cases r <;> simp_all [calleeSaved, slots]

omit [Kraken.Labels] in
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 80 := by decide

theorem pre_areas (hpre : LinearTransposePre ws m0) :
    Areas m0 linearTransposeStack (wsR m0) (rsR m0) := hpre.2.2.2.2

theorem wsOff (hpre : LinearTransposePre ws m0) : WsOff m0 linearTransposeStack (wsR m0) :=
  wsOff_of_areas (pre_areas hpre) hpre.1

/-- **An element of the weights**, in a body. -/
theorem w_at (hpre : LinearTransposePre ws m0) (hb : Body m0 st) {i : Nat} (hi : i < 1600) :
    NativeRustcVm.EWAt st.dmem (wA m0 + BitVec.ofNat 64 (24 * i)) (ws.getD i 0) := by
  obtain ⟨hS, -, hsz, hw, hA⟩ := hpre
  have hi' : i < ws.toList.length := by simp [hsz, LeanVM.Protocol.Verifier.keccakBits]; omega
  have h := NativeRustcVm.EWsAt.getElem hw hi'
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi'), Option.getD_some]
  simp only [Array.getElem_toList] at h
  exact hb.bytesAt hA hS (r := ⟨wA m0, weightsBytes⟩) (by simp)
    (by rw [NativeRustcVm.length_ewBytes]; show 24 * i + 24 ≤ 38400; omega) h

/-! ## `KECCAK_RHO` -/

omit [Kraken.Labels] in
theorem rhoBytes_length : rhoBytes.length = 100 := by decide

omit [Kraken.Labels] in
theorem rho_lt {l : Nat} (hl : l < 25) : keccakRhoW.getD l 0 < 64 := by
  interval_cases l <;> decide

omit [Kraken.Labels] in
theorem rho_word {l : Nat} (hl : l < 25) :
    BitVec.ofInt 64 (Int.ofBytes ((List.range 4).map fun i ↦ rhoBytes.getD (4 * l + i) 0)) =
      BitVec.ofNat 64 (keccakRhoW.getD l 0) := by
  interval_cases l <;> decide

/-- `KECCAK_RHO` in a body. -/
theorem rho_at (hpre : LinearTransposePre ws m0) (hb : Body m0 st) :
    NativeRustcVm.BytesAt st.dmem rhoAddr rhoBytes := by
  obtain ⟨hS, hrho, -, -, hA⟩ := hpre
  have h := hb.bytesAt hA hS (r := rhoRegion) (o := 0) (by simp)
    (by rw [rhoBytes_length]; rfl) (by rw [NativeRustcVm.addr_add_zero]; exact hrho)
  rwa [NativeRustcVm.addr_add_zero] at h

/-- **ρ of a lane**, loaded as a `u32`. -/
theorem load_rho {env : Env} {r : Nat} (hb : env.base r = rhoAddr)
    (h : NativeRustcVm.BytesAt env.mem0 rhoAddr rhoBytes) {l : Nat} (hl : l < 25) :
    env.load r (4 * l) 4 = BitVec.ofNat 64 (keccakRhoW.getD l 0) := by
  rw [← rho_word hl]
  unfold Env.load
  congr 2
  refine List.map_congr_left fun i hi ↦ ?_
  have hi : i < 4 := List.mem_range.mp hi
  have hlt : 4 * l + i < rhoBytes.length := by rw [rhoBytes_length]; omega
  rw [hb, h _ hlt, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some]

omit [Kraken.Labels] in
/-- An index scaled by `4` (`[xn, xm, lsl #2]`). -/
theorem memExtend2_toNat (x : BitVec 64) :
    (BitVec.ofInt 64 (x.apply_mem_extend ⟨.UXTX, .E2⟩)).toNat = x.toNat * 4 % 2 ^ 64 := by
  simp only [BitVec.apply_mem_extend, BitVec.unsigned]
  rw [Int.shiftLeft_eq, BitVec.toNat_ofInt]
  push_cast
  omega

omit [Kraken.Labels] in
theorem ctx_keep {st' : MachineData} (h : Ctx m0 st) (hb : Body m0 st')
    (e : ∀ r ∈ [XReg.X19, .X20, .X21, .X22], st'.regs.getXReg r = st.regs.getXReg r) : Ctx m0 st' :=
  ⟨hb, (e .X19 (by simp)).trans h.x19, (e .X20 (by simp)).trans h.x20,
    (e .X21 (by simp)).trans h.x21, (e .X22 (by simp)).trans h.x22⟩

theorem wok (h : LinearTransposePre ws m0) : (⟨wA m0, 38400⟩ : Region).Ok m0.dmem :=
  Areas.ok (pre_areas h) (Or.inr (by simp [rsR, weightsBytes]))

theorem gok (h : LinearTransposePre ws m0) : (⟨gA m0, 38400⟩ : Region).Ok m0.dmem :=
  Areas.ok (pre_areas h) (Or.inl (by simp [wsR, weightsBytes]))

theorem cok (h : LinearTransposePre ws m0) : (⟨cA m0, 7680⟩ : Region).Ok m0.dmem :=
  Areas.ok (pre_areas h) (Or.inl (by simp [wsR]))

theorem ook (h : LinearTransposePre ws m0) : (⟨oA m0, 38400⟩ : Region).Ok m0.dmem :=
  Areas.ok (pre_areas h) (Or.inl (by simp [wsR, weightsBytes]))

omit [Kraken.Labels] in
theorem slice_ok {r : Region} (hr : r.Ok m0.dmem) (hb : Body m0 st) {offset size : Nat}
    (hle : offset + size ≤ r.size) :
    (⟨r.addr + BitVec.ofNat 64 offset, size⟩ : Region).Ok st.dmem :=
  let ⟨hmap, hw⟩ := sub_ok hr hle
  ⟨Mapped.kept' hmap hb.kept, hw⟩

omit [Kraken.Labels] in
theorem g_index (ws : Array EW) {l z : Nat} (hz : z < 64) :
    gF ws (64 * l + z) = gW ws l z := by
  simp only [gF, show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

omit [Kraken.Labels] in
theorem c_index (ws : Array EW) {x z : Nat} (hz : z < 64) :
    cF ws (64 * x + z) = colW ws x z := by
  simp only [cF, show (64 * x + z) / 64 = x by omega, show (64 * x + z) % 64 = z by omega]

omit [Kraken.Labels] in
theorem o_index (ws : Array EW) {l z : Nat} (hz : z < 64) :
    oF ws (64 * l + z) = outW ws l z := by
  simp only [oF, show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

omit [Kraken.Labels] in
theorem and63_nat (x : BitVec 64) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

omit [Kraken.Labels] in
theorem pi_lt {l : Nat} (hl : l < 25) : keccakPi l < 25 := by
  unfold keccakPi
  omega

omit [Kraken.Labels] in
theorem natBV {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem writeElement (hpre : LinearTransposePre ws m0) {st' : MachineData}
    (hb : Body m0 st) {env : Env} {S S' : SState} (hm : Match env S st) (hm' : Match env S' st')
    (hwf : env.WF) (hd : env.mem0 = st.dmem)
    {i offset : Nat} {r : Region} (hr : r ∈ wsR m0) (hle : offset + 24 ≤ r.size)
    (hreg : env.regions[i]? = some (r.addr + BitVec.ofNat 64 offset, 24))
    (hk : keepsRegs S S' [.X28, .X29] = true)
    (hmem : ∀ w ∈ S'.mem, w.r = i ∧ w.off + w.n ≤ 24) :
    Body m0 st' ∧ SameOutside st.dmem st'.dmem (InRange (r.addr + BitVec.ofNat 64 offset) 24) := by
  have hrw := (Areas.ok (pre_areas hpre) (Or.inl hr)).2
  have hw : NoWrap (r.addr + BitVec.ofNat 64 offset) 24 := hrw.sub hle
  have hwr (p) (hp : Written env S' p) : InRange (r.addr + BitVec.ofNat 64 offset) 24 p :=
    Written.inRange hreg hw hmem hp
  exact ⟨hb.write hpre.1 (by decide) slots_le (wsOff hpre) hm hm' hwf hd.symm free_ok hk
    (fun p hp ↦ ⟨r, hr, inRange_mono (hwr p hp) hle⟩),
    hd ▸ NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) hwr⟩

omit [Kraken.Labels] in
theorem grow {st' : MachineData} {a : BitVec 64} {f : Nat → EW} {n : Nat}
    (h : ElemsAt st.dmem a f n) (hw : NoWrap a (24 * (n + 1)))
    (hs : SameOutside st.dmem st'.dmem (InRange (a + BitVec.ofNat 64 (24 * n)) 24))
    (hv : NativeRustcVm.EWAt st'.dmem (a + BitVec.ofNat 64 (24 * n)) (f n)) :
    ElemsAt st'.dmem a f (n + 1) := by
  refine h.grow hw hs fun j hj ↦ ?_
  have : j = 0 := by omega
  simpa [this] using hv

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
