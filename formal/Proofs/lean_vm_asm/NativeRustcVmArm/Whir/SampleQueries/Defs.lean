module

public import NativeRustcVmArm.Whir.SampleQueries.Exec
public import NativeRustcVmArm.Whir.MathFrame
public import NativeRustcVmArm.Whir.TFrame
public import NativeRustcVm.Whir.Buf
public import NativeRustcVm.Whir.Per

/-! The two query sampling loops, over 192-bit challenges and their windows. -/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Ring (Fr base)
open NativeRustcVm (BufWordsAt EWAt WordAt)

@[expose] public section

abbrev dep (m : MachineData) : Nat := m.regs.X1.toNat
abbrev cnt (m : MachineData) : Nat := m.regs.X2.toNat
abbrev tA (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
abbrev oA (m : MachineData) : BitVec 64 := m.regs.X3.toBitVec
abbrev fA (m : MachineData) : BitVec 64 := base m 128

/-- The caller sees only writes to the query buffer, transcript and stack. -/
def outs (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (oA m) queryBufBytes p ∨ InRange (tA m) tstateBytes p

abbrev SFr (m st : MachineData) : Prop := Fr m 128 sampleQueriesStack slots [] (outs m) st

/-- The original model output is the prefix already written, followed by the remaining run. -/
def Prefix (s0 : TState) (m : MachineData) (j r : Nat) (s : TState) (qs : List UInt64) : Prop :=
  auxP (dep m) (cnt m) (cnt m) s0 =
    (qs.toArray ++ (auxP (dep m) (cnt m - j) r s).1, (auxP (dep m) (cnt m - j) r s).2)

theorem Prefix.initial (s : TState) (m : MachineData) : Prefix s m 0 (cnt m) s [] := by
  simp [Prefix]

theorem Prefix.doneFuel {s0 s : TState} {m : MachineData} {r : Nat} {qs : List UInt64}
    (h : Prefix s0 m (cnt m) r s qs) :
    auxP (dep m) (cnt m) (cnt m) s0 = (qs.toArray, s) := by
  simpa [Prefix, auxP_zero_left] using h

theorem Prefix.doneRemaining {s0 s : TState} {m : MachineData} {j : Nat} {qs : List UInt64}
    (h : Prefix s0 m j 0 s qs) :
    auxP (dep m) (cnt m) (cnt m) s0 = (qs.toArray, s) := by
  simpa [Prefix, auxP_zero_right] using h

theorem word_toNat_add {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem word_toNat_sub {x y : UInt64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [UInt64.toNat_sub, show 2 ^ 64 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 64 by
    have := y.toNat_lt
    omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.toNat_lt; omega)]

theorem word_bits {x : UInt64} {n : Nat} (h : x.toNat = n) : x.toBitVec = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.toNat_lt]

theorem word_zero_iff (x : UInt64) : x.toBitVec = 0#64 ↔ x.toNat = 0 := by
  constructor
  · intro h
    exact congrArg BitVec.toNat h
  · exact word_bits

theorem cnt_le [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {m : MachineData}
    (h : SampleQueriesPre a s m) : cnt m ≤ queryCap := h.2.2.1

/-- Registers held fixed through both loops. -/
structure Fixed (m st : MachineData) : Prop where
  out : st.regs.X19 = m.regs.X3
  count : st.regs.X20 = m.regs.X2
  depth : st.regs.X21 = m.regs.X1
  per : st.regs.X24.toNat = 192 / dep m

theorem Fixed.keep {m st st' : MachineData} (hf : Fixed m st)
    (hr : ∀ r, calleeSaved r = true → st'.regs.getXReg r = st.regs.getXReg r) : Fixed m st' :=
  ⟨(hr .X19 rfl).trans hf.out, (hr .X20 rfl).trans hf.count, (hr .X21 rfl).trans hf.depth,
    (congrArg UInt64.toNat (hr .X24 rfl)).trans hf.per⟩

theorem Fixed.move {m st st' : MachineData} (hf : Fixed m st)
    (h19 : st'.regs.X19 = st.regs.X19) (h20 : st'.regs.X20 = st.regs.X20)
    (h21 : st'.regs.X21 = st.regs.X21) (h24 : st'.regs.X24 = st.regs.X24) : Fixed m st' :=
  ⟨h19.trans hf.out, h20.trans hf.count, h21.trans hf.depth,
    (congrArg UInt64.toNat h24).trans hf.per⟩

/-- A fresh outer iteration at b6. It may immediately return if no windows remain. -/
structure Outer (a : NativeRustcVm.Region) (s0 : TState) (m : MachineData) (j r : Nat) (s : TState)
    (qs : List UInt64) (st : MachineData) : Prop where
  fr : SFr m st
  regs : Fixed m st
  transcript : st.regs.X23 = m.regs.X0
  iterations : st.regs.X25.toNat = j
  cap : st.regs.X26.toNat = queryCap
  remaining : st.regs.X27.toNat = r
  count : st.regs.X29.toNat = qs.length
  spill : WordAt st.dmem (fA m) m.regs.X0
  jlt : j < cnt m
  len : qs.length + r = cnt m
  ts : TStateAt st.dmem (tA m) a s
  buf : BufWordsAt st.dmem (oA m) queryCap qs
  model : Prefix s0 m j r s qs

/-- Just before taking the `i`th window of the current challenge at b10. -/
structure Inner (a : NativeRustcVm.Region) (s0 : TState) (m : MachineData) (j r : Nat) (s : TState)
    (qs : List UInt64) (n i : Nat) (st : MachineData) : Prop where
  fr : SFr m st
  regs : Fixed m st
  chunkCount : st.regs.X22.toNat = n
  shift : st.regs.X23.toNat = i * dep m
  iterations : st.regs.X25.toNat = j
  capDiff : st.regs.X26.toBitVec = BitVec.ofNat 64 (qs.length + i) - BitVec.ofNat 64 queryCap
  remaining : st.regs.X27.toNat = r
  chunkLeft : st.regs.X28.toNat = n - i
  count : st.regs.X29.toNat = qs.length + i + 1
  spill : WordAt st.dmem (fA m) m.regs.X0
  challenge : EWAt st.dmem (off (fA m) 8) (sq s).1
  jlt : j < cnt m
  len : qs.length + r = cnt m
  nonzero : r ≠ 0
  dpos : 0 < dep m
  dle : dep m ≤ 192
  chunk_len : n = min (192 / dep m) r
  ilt : i < n
  ts : TStateAt st.dmem (tA m) a (sq s).2
  buf : BufWordsAt st.dmem (oA m) queryCap (qs ++ ((chunk (dep m) (sq s).1 n).toList.take i))
  model : Prefix s0 m j r s qs

/-- At b5 the chunk is done, but the iteration and remaining counters have not advanced. -/
structure Advance (a : NativeRustcVm.Region) (s0 : TState) (m : MachineData) (j r n : Nat)
    (s : TState) (qs : List UInt64) (st : MachineData) : Prop where
  fr : SFr m st
  regs : Fixed m st
  chunkCount : st.regs.X22.toNat = n
  transcript : st.regs.X23 = m.regs.X0
  iterations : st.regs.X25.toNat = j
  cap : st.regs.X26.toNat = queryCap
  remaining : st.regs.X27.toNat = r
  count : st.regs.X29.toNat = qs.length
  spill : WordAt st.dmem (fA m) m.regs.X0
  jlt : j < cnt m
  nr : n ≤ r
  len : qs.length + (r - n) = cnt m
  ts : TStateAt st.dmem (tA m) a s
  buf : BufWordsAt st.dmem (oA m) queryCap qs
  model : Prefix s0 m (j + 1) (r - n) s qs

end

end NativeRustcVmArm.Whir.SampleQueries
