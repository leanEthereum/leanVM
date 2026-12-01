module

public import X86.Pilot.NC32Walks
public import X86.Cfg.Tac2

/-!
# `New_call_32`: `Folded::transpose`'s pool task, the contract and the invariants

`Folded::transpose(v, n_lanes)` (`crates/stable_prover/pcs/src/whir_lanes.rs`) collects chunks of 8 words: chunk `k`,
with `(l, c) = (8 k / stride, 8 k % stride)`, holds `v[(c + j) n_lanes + l]` at `j` when `c + j < len`, else zero.
The task runs `k` over its range `s..e` (RSI, RDX). The closure (RDI) holds `&stride`, `&len`, `v`'s pointer and
length, `&n_lanes` and the output's base. A zero stride traps (the Rust's division panics), so does an index past
`v` (its bounds check).
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_fc11af1c X86.Pilot.NC32Walks

@[expose] public section

/-- The closure and its words. -/
def clo (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 o)
def wP (m : MachineData) : BitVec 64 := cw m 0
def hP (m : MachineData) : BitVec 64 := cw m 8
def srcP (m : MachineData) : BitVec 64 := cw m 16
def nP (m : MachineData) : BitVec 64 := cw m 32
def outP (m : MachineData) : BitVec 64 := cw m 40
/-- `stride`, `len`, `n_lanes`, `v.len()`. -/
def W (m : MachineData) : Nat := (word m.dmem (wP m)).toNat
def H (m : MachineData) : Nat := (word m.dmem (hP m)).toNat
def N (m : MachineData) : Nat := (word m.dmem (nP m)).toNat
def sLen (m : MachineData) : Nat := (cw m 24).toNat
/-- The task's range. -/
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Chunk `i`'s lane and column. -/
def qOf (m : MachineData) (i : Nat) : Nat := 8 * i / W m
def rOf (m : MachineData) (i : Nat) : Nat := 8 * i % W m
/-- Element `j`'s source index. -/
def idx (m : MachineData) (i j : Nat) : Nat := (rOf m i + j) * N m + qOf m i
/-- Element `j` of chunk `i`, its two words. -/
def eLo (m : MachineData) (i j : Nat) : BitVec 64 :=
  if rOf m i + j < H m then word m.dmem (srcP m + BitVec.ofNat 64 (16 * idx m i j)) else 0
def eHi (m : MachineData) (i j : Nat) : BitVec 64 :=
  if rOf m i + j < H m then word m.dmem (srcP m + BitVec.ofNat 64 (16 * idx m i j + 8)) else 0
/-- Chunk `i` of the output. -/
def rowA (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (128 * i)
def outOf (m : MachineData) : BitVec 64 := rowA m (sOf m)
/-- The stack, from 320 below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 320
/-- The bytes a point may have changed: the first `n` bytes of the chunks, the stack below the return address. -/
def Xr (m : MachineData) (n : Nat) (q : BitVec 64) : Prop := InRange (outOf m) n q ∨ InRange (F m) 320 q
/-- The frame's words: the closure's first word, the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, wP m), (272, m.regs.get64 .rbx), (280, m.regs.get64 .r12), (288, m.regs.get64 .r13),
    (296, m.regs.get64 .r14), (304, m.regs.get64 .r15), (312, m.regs.get64 .rbp), (320, word m.dmem (rspOf m))]
/-- Chunk `i` written. -/
def RowOk (d : DataMem) (m : MachineData) (i : Nat) : Prop :=
  ∀ t < 8, word d (rowA m i + BitVec.ofNat 64 (16 * t)) = eLo m i t ∧
    word d (rowA m i + BitVec.ofNat 64 (16 * t + 8)) = eHi m i t

/-- The precondition: the stack (320 bytes below the return address), the closure, the three cells, `v` and the
range's chunks data memory, not wrapping, apart as the Rust's borrows are; a nonzero stride; every index the range
reads within `v`; `8 e + 8` below `2^64` (LTO computes `8 k` and `c + j` in 64 bits). -/
structure Pre (m : MachineData) : Prop where
  kLo : 320 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 328
  kNw : NoWrap (F m) 328
  cMap : Mapped m.dmem (clo m) 48
  cNw : NoWrap (clo m) 48
  cK : Apart (clo m) 48 (F m) 328
  wMap : Mapped m.dmem (wP m) 8
  wNw : NoWrap (wP m) 8
  wK : Apart (wP m) 8 (F m) 328
  hMap : Mapped m.dmem (hP m) 8
  hNw : NoWrap (hP m) 8
  hK : Apart (hP m) 8 (F m) 328
  wh : Apart (wP m) 8 (hP m) 8
  nMap : Mapped m.dmem (nP m) 8
  nNw : NoWrap (nP m) 8
  nK : Apart (nP m) 8 (F m) 328
  sMap : Mapped m.dmem (srcP m) (16 * sLen m)
  sNw : NoWrap (srcP m) (16 * sLen m)
  sK : Apart (srcP m) (16 * sLen m) (F m) 328
  oMap : Mapped m.dmem (outOf m) (128 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (128 * (eOf m - sOf m))
  oK : Apart (outOf m) (128 * (eOf m - sOf m)) (F m) 328
  oC : Apart (outOf m) (128 * (eOf m - sOf m)) (clo m) 48
  oW : Apart (outOf m) (128 * (eOf m - sOf m)) (wP m) 8
  oH : Apart (outOf m) (128 * (eOf m - sOf m)) (hP m) 8
  oN : Apart (outOf m) (128 * (eOf m - sOf m)) (nP m) 8
  oS : Apart (outOf m) (128 * (eOf m - sOf m)) (srcP m) (16 * sLen m)
  big : 8 * eOf m + 8 ≤ 2 ^ 64
  wnz : W m ≠ 0
  bnd : ∀ i, sOf m ≤ i → i < eOf m → ∀ j < 8, rOf m i + j < H m → idx m i j < sLen m

/-- The postcondition: chunk `i` of the range written; every byte outside the chunks and the stack below the return
address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → RowOk m'.dmem m i) ∧
    SameOutside m.dmem m'.dmem (Xr m (128 * (eOf m - sOf m))) ∧ Saved m m'

section
variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At chunk `i`'s head, chunks `s..i` written. -/
structure Head (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 18)
  ge : sOf m ≤ i
  lt : i < eOf m
  rcx : st.data.regs.get64 .rcx = m.regs.get64 .rdx
  r8 : st.data.regs.get64 .r8 = outP m
  r10 : st.data.regs.get64 .r10 = hP m
  r11 : st.data.regs.get64 .r11 = srcP m
  rbx : st.data.regs.get64 .rbx = cw m 24
  rdi : st.data.regs.get64 .rdi = nP m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  rsp : rspOf st.data = F m + BitVec.ofNat 64 120
  cf : CallFrame m (F m) (ws m) st.data
  done : ∀ t, sOf m ≤ t → t < i → RowOk st.data.dmem m t
  frame : SameOutside m.dmem st.data.dmem (Xr m (128 * (i - sOf m)))

end

/-- In chunk `i` before element `j`: elements `0..j` in the scratch. -/
structure Body (m : MachineData) (i j : Nat) (d : MachineData) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  j8 : j ≤ 8
  rcx : d.regs.get64 .rcx = m.regs.get64 .rdx
  r8 : d.regs.get64 .r8 = outP m
  r10 : d.regs.get64 .r10 = hP m
  r11 : d.regs.get64 .r11 = srcP m
  rbx : d.regs.get64 .rbx = cw m 24
  rdi : d.regs.get64 .rdi = nP m
  rsi : d.regs.get64 .rsi = BitVec.ofNat 64 i
  rsp : rspOf d = F m + BitVec.ofNat 64 120
  rax : d.regs.get64 .rax = BitVec.ofNat 64 (qOf m i)
  rdx : d.regs.get64 .rdx = BitVec.ofNat 64 (rOf m i)
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (H m)
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (i + 1)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 j
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (16 * j)
  cf : CallFrame m (F m) (ws m) d
  done : ∀ t, sOf m ≤ t → t < i → RowOk d.dmem m t
  frame : SameOutside m.dmem d.dmem (Xr m (128 * (i - sOf m)))
  scr : ∀ t < j, word d.dmem (F m + BitVec.ofNat 64 (8 + 16 * t)) = eLo m i t ∧
    word d.dmem (F m + BitVec.ofNat 64 (16 + 16 * t)) = eHi m i t

section
variable [XHostV]

/-- At element `j`'s turn (the copy once `j = 8`). -/
def Inner (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + if j = 8 then 52 else 30) ∧ Body m i j st.data

/-- Past element `j`'s tests: the index in RBP. -/
def Mid (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 38) ∧ j < 8 ∧ Body m i j st.data ∧ rOf m i + j < H m ∧
    st.data.regs.get64 .rbp = BitVec.ofNat 64 (idx m i j)

end

theorem f_nat {m : MachineData} (hpre : Pre m) : (F m).toNat = (rspOf m).toNat - 320 := toNat_below hpre.kLo

theorem fk (m : MachineData) : F m + BitVec.ofNat 64 320 = rspOf m := below_add _ _

theorem row_eq {m : MachineData} {t : Nat} (h : sOf m ≤ t) :
    rowA m t = outOf m + BitVec.ofNat 64 (128 * (t - sOf m)) := by
  unfold outOf rowA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * sOf m + 128 * (t - sOf m) = 128 * t by omega]

/-- A range apart from the chunks and the stack keeps its bytes through a point's frame. -/
theorem keepA {m : MachineData} (hpre : Pre m) {d : DataMem} {n : Nat} (hn : n ≤ 128 * (eOf m - sOf m))
    (hf : SameOutside m.dmem d (Xr m n)) {a : BitVec 64} {L : Nat} (hna : NoWrap a L)
    (ho : Apart a L (outOf m) (128 * (eOf m - sOf m))) (hk : Apart a L (F m) 328) {o : Nat} (ho8 : o + 8 ≤ L) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h)
  · exact not_inRange_of_apart (ho.mono (Nat.le_refl _) hn) hna (hpre.oNw.mono hn) (by omega) h
  · exact not_inRange_of_apart (hk.mono (Nat.le_refl _) (by omega)) hna (hpre.kNw.mono (by omega)) (by omega) h

theorem keep0 {m : MachineData} (hpre : Pre m) {d : DataMem} {n : Nat} (hn : n ≤ 128 * (eOf m - sOf m))
    (hf : SameOutside m.dmem d (Xr m n)) {a : BitVec 64} (hna : NoWrap a 8)
    (ho : Apart a 8 (outOf m) (128 * (eOf m - sOf m))) (hk : Apart a 8 (F m) 328) : word d a = word m.dmem a := by
  have h := keepA hpre hn hf hna ho hk (o := 0) (by omega)
  rwa [BitVec.add_zero] at h

end

end X86.Pilot.NC32
