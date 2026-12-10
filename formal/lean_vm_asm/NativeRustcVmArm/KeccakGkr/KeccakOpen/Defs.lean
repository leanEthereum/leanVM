module

public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Model
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.States

/-!
# `keccak_open`: the context

The entry's regions (`fbA` the 2208-byte frame, `slA` the slot point, `rwA` the rows, `scA` the
`Scaled`, the regions written `wsOf` and read `rsOf`), the body (`Body`), the regions as numbers
(`Nums`, `nums_of`), and the bytes a step of the fold may change (`Safe`: the stack below the
frame's words, the frame's buffers, the rows, the `Scaled`).
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (tstateBytes TStateAt)
open NativeRustcVm.KeccakGkr (rowsBytes weightsBytes)
open NativeRustcVm.Field (scaledBytes)

@[expose] public section

/-- The frame's base. -/
abbrev fbA (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 2208
/-- The slot point. -/
abbrev slA (m0 : MachineData) : BitVec 64 := openSlot m0
/-- The rows. -/
abbrev rwA (m0 : MachineData) : BitVec 64 := openRows m0
/-- The `Scaled`. -/
abbrev scA (m0 : MachineData) : BitVec 64 := openScaled m0
/-- The slot point's address, a word. -/
abbrev slW (m0 : MachineData) : UInt64 := UInt64.ofBitVec (slA m0)
/-- The `TState`. -/
abbrev tA (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
/-- The result. -/
abbrev oA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
/-- SP at the entry, a number. -/
abbrev spN (m0 : MachineData) : Nat := m0.regs.SP.toBitVec.toNat

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(2200, .X19), (2192, .X20), (2184, .X21), (2176, .X22), (2168, .X23), (2160, .X24),
    (2152, .X25), (2144, .X26), (2136, .X27), (2128, .X28), (2112, .X29), (2120, .X30)]

/-- The regions `keccak_open` writes. -/
abbrev wsOf (m0 : MachineData) : List Region :=
  [⟨oA m0, 24⟩, ⟨tA m0, tstateBytes⟩, ewsRegion (openSlot m0) qkeccakSlotBits,
    ⟨openRows m0, rowsBytes⟩, ⟨openScaled m0, scaledBytes⟩]

/-- The regions `keccak_open` reads. -/
abbrev rsOf [Labels] (a : Region) (c : KeccakClaimW) (m0 : MachineData) : List Region :=
  [a, ewsRegion m0.regs.X3.toBitVec c.point.size, ⟨m0.regs.X5.toBitVec, weightsBytes⟩,
    rcRegion, ⟨m0.regs.SP.toBitVec, 40⟩]

/-- The body: the 2208-byte frame, the outputs written. -/
abbrev Body [Labels] (m0 st : MachineData) : Prop :=
  Frame m0 2208 keccakOpenStack slots (wsOf m0) st

/-- **The regions as numbers**: none wraps; the stack, the outputs and the regions read apart. -/
structure Nums (a : Region) (m0 : MachineData) : Prop where
  hN : 3088 ≤ spN m0
  al : spN m0 % 16 = 0
  argW : spN m0 + 40 ≤ 2 ^ 64
  oW : (oA m0).toNat + 24 ≤ 2 ^ 64
  oS : (oA m0).toNat + 24 ≤ spN m0 - 3088 ∨ spN m0 ≤ (oA m0).toNat
  tW : (tA m0).toNat + 688 ≤ 2 ^ 64
  tS : (tA m0).toNat + 688 ≤ spN m0 - 3088 ∨ spN m0 ≤ (tA m0).toNat
  sW : (slA m0).toNat + 96 ≤ 2 ^ 64
  sS : (slA m0).toNat + 96 ≤ spN m0 - 3088 ∨ spN m0 ≤ (slA m0).toNat
  rW : (rwA m0).toNat + 65536 ≤ 2 ^ 64
  rS : (rwA m0).toNat + 65536 ≤ spN m0 - 3088 ∨ spN m0 ≤ (rwA m0).toNat
  xW : (scA m0).toNat + 22528 ≤ 2 ^ 64
  xS : (scA m0).toNat + 22528 ≤ spN m0 - 3088 ∨ spN m0 ≤ (scA m0).toNat
  wW : a.addr.toNat + a.size ≤ 2 ^ 64
  wS : a.addr.toNat + a.size ≤ spN m0 - 3088 ∨ spN m0 ≤ a.addr.toNat
  o_t : (oA m0).toNat + 24 ≤ (tA m0).toNat ∨ (tA m0).toNat + 688 ≤ (oA m0).toNat
  o_s : (oA m0).toNat + 24 ≤ (slA m0).toNat ∨ (slA m0).toNat + 96 ≤ (oA m0).toNat
  o_r : (oA m0).toNat + 24 ≤ (rwA m0).toNat ∨ (rwA m0).toNat + 65536 ≤ (oA m0).toNat
  o_x : (oA m0).toNat + 24 ≤ (scA m0).toNat ∨ (scA m0).toNat + 22528 ≤ (oA m0).toNat
  t_s : (tA m0).toNat + 688 ≤ (slA m0).toNat ∨ (slA m0).toNat + 96 ≤ (tA m0).toNat
  t_r : (tA m0).toNat + 688 ≤ (rwA m0).toNat ∨ (rwA m0).toNat + 65536 ≤ (tA m0).toNat
  t_x : (tA m0).toNat + 688 ≤ (scA m0).toNat ∨ (scA m0).toNat + 22528 ≤ (tA m0).toNat
  s_r : (slA m0).toNat + 96 ≤ (rwA m0).toNat ∨ (rwA m0).toNat + 65536 ≤ (slA m0).toNat
  s_x : (slA m0).toNat + 96 ≤ (scA m0).toNat ∨ (scA m0).toNat + 22528 ≤ (slA m0).toNat
  r_x : (rwA m0).toNat + 65536 ≤ (scA m0).toNat ∨ (scA m0).toNat + 22528 ≤ (rwA m0).toNat
  o_w : (oA m0).toNat + 24 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (oA m0).toNat
  s_w : (slA m0).toNat + 96 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (slA m0).toNat
  r_w : (rwA m0).toNat + 65536 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (rwA m0).toNat
  x_w : (scA m0).toNat + 22528 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (scA m0).toNat
  t_a : (tA m0).toNat + 688 ≤ spN m0 ∨ spN m0 + 40 ≤ (tA m0).toNat
  s_a : (slA m0).toNat + 96 ≤ spN m0 ∨ spN m0 + 40 ≤ (slA m0).toNat
  x_a : (scA m0).toNat + 22528 ≤ spN m0 ∨ spN m0 + 40 ≤ (scA m0).toNat

/-- The bytes a step of the fold may change: the stack below the frame's words, the frame's
buffers, the rows, the `Scaled`. -/
def Safe (m0 : MachineData) (q : BitVec 64) : Prop :=
  (spN m0 - 3088 ≤ q.toNat ∧ q.toNat < spN m0 - 2208) ∨
    (spN m0 - 2168 ≤ q.toNat ∧ q.toNat < spN m0 - 96) ∨
    ((rwA m0).toNat ≤ q.toNat ∧ q.toNat < (rwA m0).toNat + 65536) ∨
    ((scA m0).toNat ≤ q.toNat ∧ q.toNat < (scA m0).toNat + 22528)

end

public section

theorem stack_eq : keccakOpenStack = 3088 := by decide

theorem slotBits_eq : qkeccakSlotBits = 6 := by decide

theorem slots_le : ∀ p ∈ slots, 2112 ≤ p.1 ∧ p.1 + 8 ≤ 2208 := by decide

theorem slots_le' : ∀ p ∈ slots, p.1 + 8 ≤ 2208 := fun p hp ↦ (slots_le p hp).2

theorem all_slots : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → r ∈ ([] : List XReg) := by
  intro r hr hn
  exfalso
  apply hn
  cases r <;> simp_all [calleeSaved, slots]

/-- An address as a number in a range from a base: inside, without wrapping. -/
theorem inRange_nat {x p : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n p ↔ x.toNat ≤ p.toNat ∧ p.toNat < x.toNat + n :=
  Sym.inRange_iff hx

theorem apart_nat {x y : BitVec 64} {n m : Nat} :
    Apart x n y m ↔ x.toNat + n ≤ y.toNat ∨ y.toNat + m ≤ x.toNat := Iff.rfl

theorem fb_toNat {m0 : MachineData} (h : 2208 ≤ spN m0) : (fbA m0).toNat = spN m0 - 2208 :=
  toNat_sub_ofNat h

theorem fb_add {m0 : MachineData} (h : 2208 ≤ spN m0) {o : Nat} (ho : o ≤ 2208) :
    (fbA m0 + BitVec.ofNat 64 o).toNat = spN m0 - 2208 + o := by
  have h2 : spN m0 < 2 ^ 64 := (m0.regs.SP.toBitVec).isLt
  rw [toNat_add_ofNat' (by rw [fb_toNat h]; omega), fb_toNat h]

/-- A region apart from the stack is apart from a part of it (`omega` alone loops here). -/
theorem sep_stack {x n sp y m : Nat} (h : x + n ≤ sp - 3088 ∨ sp ≤ x) (hle : sp - 3088 ≤ y)
    (hy : y + m ≤ sp) : x + n ≤ y ∨ y + m ≤ x := by
  rcases h with h | h
  · exact .inl (Nat.le_trans h hle)
  · exact .inr (Nat.le_trans hy h)

theorem stackBelow_nat {m0 : MachineData} (h : 3088 ≤ spN m0) :
    (stackBelow m0 keccakOpenStack).toNat = spN m0 - 3088 := by
  rw [stack_eq]; exact toNat_sub_ofNat h

section
variable [Labels] {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

theorem pre_areas (h : KeccakOpenPre a s c m0) :
    Areas m0 keccakOpenStack (wsOf m0) (rsOf a c m0) :=
  h.2.2.2.2.2.2.2.2.2

theorem wsOff (h : KeccakOpenPre a s c m0) : WsOff m0 keccakOpenStack (wsOf m0) :=
  wsOff_of_areas (pre_areas h) h.1

/-- **The regions as numbers** from the precondition. -/
theorem nums_of (h : KeccakOpenPre a s c m0) : Nums a m0 := by
  have hA := pre_areas h
  have hS := h.1
  have hN : 3088 ≤ spN m0 := by have := hS.2.1; rw [stack_eq] at this; exact this
  have hsb := stackBelow_nat hN
  have er : rowsBytes = 65536 := by decide
  have et : tstateBytes = 688 := by decide
  have ex : scaledBytes = 22528 := by decide
  have es : 16 * qkeccakSlotBits = 96 := by rw [slotBits_eq]
  have ws : ∀ w ∈ wsOf m0, w.addr.toNat + w.size ≤ 2 ^ 64 ∧
      (w.addr.toNat + w.size ≤ spN m0 - 3088 ∨ spN m0 ≤ w.addr.toNat) := fun w hw ↦ by
    have := Areas.apart_stack hA hw
    rw [apart_nat, hsb, stack_eq] at this
    exact ⟨(Areas.ok hA (.inl hw)).2, by omega⟩
  have rs : ∀ r ∈ rsOf a c m0, r.addr.toNat + r.size ≤ 2 ^ 64 ∧
      (r.addr.toNat + r.size ≤ spN m0 - 3088 ∨ spN m0 ≤ r.addr.toNat) := fun r hr ↦ by
    have := Areas.stack_rs hA hr
    rw [apart_nat, hsb, stack_eq] at this
    exact ⟨(Areas.ok hA (.inr hr)).2, by omega⟩
  have wr : ∀ w ∈ wsOf m0, ∀ r ∈ rsOf a c m0, Apart w.addr w.size r.addr r.size :=
    fun w hw r hr ↦ Areas.apart_rs hA hw hr
  have ww := fun i j hi hj hij ↦ Areas.apart_ws hA (i := i) (j := j) hi hj hij
  simp only [wsOf, rsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ewsRegion, er, et, ex, es] at ws rs wr
  obtain ⟨⟨oW, oS⟩, ⟨tW, tS⟩, ⟨sW, sS⟩, ⟨rW, rS⟩, ⟨xW, xS⟩⟩ := ws
  obtain ⟨⟨wW, wS⟩, -, -, -, ⟨gW, -⟩⟩ := rs
  obtain ⟨⟨o_w, -, -, -, -⟩, ⟨-, -, -, -, t_a⟩, ⟨s_w, -, -, -, s_a⟩, ⟨r_w, -, -, -, -⟩,
    ⟨x_w, -, -, -, x_a⟩⟩ := wr
  have o_t := ww 0 1 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have o_s := ww 0 2 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have o_r := ww 0 3 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have o_x := ww 0 4 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have t_s := ww 1 2 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have t_r := ww 1 3 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have t_x := ww 1 4 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have s_r := ww 2 3 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have s_x := ww 2 4 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  have r_x := ww 3 4 (by simp [wsOf]) (by simp [wsOf]) (by decide)
  simp only [wsOf, List.getElem_cons_zero, List.getElem_cons_succ, ewsRegion, er, et, ex, es,
    apart_nat] at o_t o_s o_r o_x t_s t_r t_x s_r s_x r_x
  exact ⟨hN, hS.1, gW, oW, oS, tW, tS, sW, sS, rW, rS, xW, xS, wW, wS, o_t, o_s, o_r, o_x, t_s,
    t_r, t_x, s_r, s_x, r_x, o_w, s_w, r_w, x_w, t_a, s_a, x_a⟩

end

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
