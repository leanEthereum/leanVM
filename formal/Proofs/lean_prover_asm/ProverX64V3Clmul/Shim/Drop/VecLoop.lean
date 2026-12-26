module

public import ProverX64V3Clmul.Shim.Drop.Env
public import ProverX64V3Clmul.Shim.Drop.Hints.Model

/-!
# A drop's inline loop over a `Vec`'s elements, each owning a `Vec`

A drop glue frees the buffers of a `Vec`'s elements, each holding a `Vec` (its capacity at `w i`,
its buffer's address at `w i + 8`, `w i` the element's `i`th, `k` bytes apart), with four blocks: the
head (`A`) tests the capacity through the cursor register `cur` (eight bytes past it), the call
(`B`) frees the buffer through `fr` (holding `free`'s address), the jump (`C`) goes to the next
(`D`), which moves `cur` on by `k` and counts `cnt` down, back to `A` or on to the end. `Loop`
records the blocks and their places, `Loop.OkK` what each block's run does for the stride `k` (the
instances check it by the kernel); `Loop.runK` is the loop, from element `i` on, by induction on the
elements left: each element's blocks `bk i` given back (its buffer's, the caller's sizes), the
registers `ks` and the locals kept.

`Loop.Ok`, `Loop.At` and `Loop.run` are the stride `32` with the blocks `vecBlock sz` (`Loop.bl`).
-/

namespace ProverX64V3Clmul.Shim.Drop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero ups_prefix)

@[expose] public section

/-- **A drop's inline loop**: the cursor, the count and `free`'s
registers, the other registers it keeps (`ks`), its blocks and their places in the program. -/
structure Loop where
  cur : Reg64
  cnt : Reg64
  fr : Reg64
  ks : List Reg64
  bA : List Directive
  bB : List Directive
  bC : List Directive
  bD : List Directive
  kA : Nat
  kD : Nat
  kE : Nat
  lD : Label
  lE : Label

/-- The test of the capacity, by `cmpq $0, -8(cur)`. -/
abbrev capZ : SBool := .cmp .eq .W64 (.load 1 0 8) (.lit 0)

/-- **What the loop's blocks do**, in a drop of frame `F`, elements `k` bytes apart: `A` tests the
capacity, on to `D` or `B`; `B` calls `free` on the buffer; `C` jumps to `D`; `D` moves the cursor on
by `k`, counts down, on to `A` or the end; each keeps the registers it does not set. -/
structure Loop.OkK [Host] (F : Fr) (L : Loop) (k : Nat) : Prop where
  hA : L.bA.IsInfixAt Host.prog L.kA
  hB : L.bB.IsInfixAt Host.prog (L.kA + L.bA.length)
  hC : L.bC.IsInfixAt Host.prog (L.kA + L.bA.length + L.bB.length)
  hD : L.bD.IsInfixAt Host.prog L.kD
  next : L.kD + L.bD.length = L.kA
  lD : Kraken.label! L.lD = Host.addrOf L.kD
  lE : Kraken.label! L.lE = Host.addrOf L.kE
  xA : ∃ S', exec L.bA (curS (F.P + 16) L.cur L.fr) = some (S', .cond capZ L.lD) ∧ S'.mem = [] ∧
    ∀ r ∈ .rsp :: L.cur :: L.cnt :: L.fr :: L.ks, S'.reg r = (curS (F.P + 16) L.cur L.fr).reg r ∧
      ((curS (F.P + 16) L.cur L.fr).reg r).isSome = true
  xB : ∃ S', exec L.bB (curS (F.P + 16) L.cur L.fr) = some (S', .call "free") ∧
    S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧ S'.reg .rsp = some (.ptr 0 0) ∧
    keeps (curS (F.P + 16) L.cur L.fr) S' = true ∧ S'.reg .rdi = some (.load 1 8 8)
  xC : ∃ S', exec L.bC (frS (F.P + 16)) = some (S', .jump L.lD) ∧ S'.mem = [] ∧
    ∀ r ∈ .rsp :: L.cur :: L.cnt :: L.fr :: L.ks, S'.reg r = (frS (F.P + 16)).reg r ∧
      ((frS (F.P + 16)).reg r).isSome = true
  xD : ∃ S', exec L.bD (frS (F.P + 16)) =
      some (S', .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg L.cnt) (.lit 1)) (.lit 0)) L.lE) ∧
    S'.mem = [] ∧ S'.reg L.cur = some (.bin .add .W64 (.lit k) (.reg L.cur)) ∧
    S'.reg L.cnt = some (.bin .sub .W64 (.reg L.cnt) (.lit 1)) ∧
    ∀ r ∈ .rsp :: L.fr :: L.ks, S'.reg r = (frS (F.P + 16)).reg r ∧ ((frS (F.P + 16)).reg r).isSome = true
  saved : ∀ r ∈ L.cur :: L.cnt :: L.fr :: L.ks, calleeSaved r = true

/-- The loop's blocks, elements `32` bytes apart. -/
abbrev Loop.Ok [Host] (F : Fr) (L : Loop) : Prop := L.OkK F 32

/-- The `i`th element's `Vec`, `k i` bytes from `w0`. -/
abbrev Loop.wk (k : Nat) (w0 : BitVec 64) (i : Nat) : BitVec 64 := w0 + BitVec.ofNat 64 (k * i)

/-- The `i`th element's `Vec`, `32 i` bytes from `w0`. -/
abbrev Loop.w (w0 : BitVec 64) (i : Nat) : BitVec 64 := w0 + BitVec.ofNat 64 (32 * i)

/-- The blocks of the `i`th element's `Vec` of `sz`-byte elements. -/
abbrev Loop.bl (d : DataMem) (sz : Nat) (w0 : BitVec 64) (i : Nat) : List Blk :=
  vecBlock sz (fieldOf d (Loop.w w0 i) 0) (fieldOf d (Loop.w w0 i) 1)

/-- The registers and locals the loop keeps: `ks` holding `kv`, the locals `L0`. -/
def Keep [Kraken.Labels] (F : Fr) (m0 : MachineData) (ks : List Reg64) (kv : Reg64 → BitVec 64)
    (L0 : BitVec 64 → Option UInt8) (st : MachineState) : Prop :=
  (∀ r ∈ ks, st.data.regs.get64 r = kv r) ∧ ∀ a, Loc F m0 a → st.data.dmem.get? a = L0 a

/-- **At element `i` of the loop**, elements `k` bytes apart, the first `i` elements' blocks `bk`
given back (`Tail`), the cursor eight bytes into element `i`'s `Vec`, the elements left in the
count, `free` in `fr`, the registers `ks` and the locals kept. -/
structure Loop.AtK [Host] (L : Loop) (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (all : List Blk)
    (m0 mp : MachineData) (kv : Reg64 → BitVec 64) (L0 : BitVec 64 → Option UInt8) (k : Nat)
    (bk : Nat → List Blk) (w0 : BitVec 64) (n : Nat) (d0 : List Blk) (i : Nat) (st : MachineState) :
    Prop where
  tail : Tail F rt S σ all m0 mp (d0 ++ ups bk i) st
  cur : st.data.regs.get64 L.cur = Loop.wk k w0 i + BitVec.ofInt 64 8
  cnt : st.data.regs.get64 L.cnt = BitVec.ofNat 64 (n - i)
  fr : st.data.regs.get64 L.fr = (Kraken.label! "free").toBitVec
  keep : Keep F m0 L.ks kv L0 st
  lt : i < n

/-- **At element `i`**, elements `32` bytes apart, their buffers `Loop.bl sz`. -/
abbrev Loop.At [Host] (L : Loop) (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (all : List Blk)
    (m0 mp : MachineData) (kv : Reg64 → BitVec 64) (L0 : BitVec 64 → Option UInt8) (sz : Nat)
    (w0 : BitVec 64) (n : Nat) (d0 : List Blk) (i : Nat) (st : MachineState) : Prop :=
  L.AtK F rt S σ all m0 mp kv L0 32 (Loop.bl m0.dmem sz w0) w0 n d0 i st

end

public section

theorem w_succ (k : Nat) (w0 : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 k) (Loop.wk k w0 i + BitVec.ofInt 64 8) =
      Loop.wk k w0 (i + 1) + BitVec.ofInt 64 8 := by
  simp only [BinOp.apply, low_W64, ext_W64, Loop.wk]
  rw [show k * (i + 1) = k * i + k by rw [Nat.mul_succ], BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (k * i) = x
  generalize BitVec.ofInt 64 8 = y
  rw [BitVec.add_comm (BitVec.ofNat 64 k), BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm y, BitVec.add_assoc x]

theorem mem4 {α : Type} {a b c e x : α} {l : List α} (h : x ∈ l) : x ∈ a :: b :: c :: e :: l :=
  .tail _ (.tail _ (.tail _ (.tail _ h)))

theorem mem2 {α : Type} {a b x : α} {l : List α} (h : x ∈ l) : x ∈ a :: b :: l :=
  .tail _ (.tail _ h)

/-- A count one less, its word. -/
theorem sub1_ofNat {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [sub1_toNat h1 hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

variable [Host] {F : Fr} {rt : Runtime} {S Sf : Nat} {σ : RtState} {objs all : List Blk}
  {m0 mp : MachineData}

section
variable (V : Pre F rt S σ objs all m0) (P : Pushed F rt S σ m0 mp) (hdk : DfKept)
  (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf) {L : Loop} {k : Nat} (hL : L.OkK F k)
  {kv : Reg64 → BitVec 64} {L0 : BitVec 64 → Option UInt8}
  {bk : Nat → List Blk} {w0 : BitVec 64} {n : Nat} {d0 : List Blk}
  (hpfx : d0 ++ ups bk n <+: all)
  (hW : ∀ i < n, ∃ B ∈ all, B ∉ d0 ++ ups bk n ∧ Within (Loop.wk k w0 i) 16 B.1 B.2)
  (hbk : ∀ i < n, (fieldOf m0.dmem (Loop.wk k w0 i) 0 = 0 → bk i = []) ∧
    (fieldOf m0.dmem (Loop.wk k w0 i) 0 ≠ 0 →
      ∃ s, bk i = [(BitVec.ofNat 64 (fieldOf m0.dmem (Loop.wk k w0 i) 1), s)]))
  (hn : n < 2 ^ 64)

include V P hdk hL hn in
/-- **`D`**, after element `i`: the cursor moved on, the count down; on to element `i + 1`, or the
end after the last. -/
theorem Loop.stepD {i : Nat} {st : MachineState}
    (T : Tail F rt S σ all m0 mp (d0 ++ ups bk (i + 1)) st)
    (hcur : st.data.regs.get64 L.cur = Loop.wk k w0 i + BitVec.ofInt 64 8)
    (hcnt : st.data.regs.get64 L.cnt = BitVec.ofNat 64 (n - i))
    (hfr : st.data.regs.get64 L.fr = (Kraken.label! "free").toBitVec)
    (K : Keep F m0 L.ks kv L0 st) (hi : i < n) (hpc : st.pc = Host.addrOf L.kD) {R : MachineState → Prop}
    (next : ∀ st', Loop.AtK L F rt S σ all m0 mp kv L0 k bk w0 n d0 (i + 1) st' → st'.pc = Host.addrOf L.kA →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', Tail F rt S σ all m0 mp (d0 ++ ups bk n) st' →
      Keep F m0 L.ks kv L0 st' → st'.pc = Host.addrOf L.kE → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨SD, hxD, hmD, hcurD, hcntD, hkD⟩ := hL.xD
  have hk0 := T.kept P
  have hwf : (FE F m0 st.data [] 0).WF := wf0 ⟨V.frm_mapped hk0, V.frm_noWrap⟩
  have hm : Match (FE F m0 st.data [] 0) (frS (F.P + 16)) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨T.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  refine T.test hdk hL.hD hxD hwf hm rfl hmD ⟨(hkD .rsp List.mem_cons_self).1,
    (hkD .rsp List.mem_cons_self).2⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg L.cnt) (.lit 1)) (.lit 0)).eval
      (FE F m0 st.data [] 0) = decide (n - i = 1) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 L.cnt) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hcnt, sub1_eq0 (by omega) (by omega)]
  have hkeep : ∀ r ∈ .rsp :: L.fr :: L.ks, st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ reg_kept hm hm1 (hkD r hr).1 (hkD r hr).2
  have K1 : Keep F m0 L.ks kv L0 st1 :=
    ⟨fun r hr ↦ (hkeep r (mem2 hr)).trans (K.1 r hr), fun a ha ↦ by rw [hd1]; exact K.2 a ha⟩
  rw [hc] at hpc1
  by_cases h1 : n - i = 1
  · simp only [h1, decide_true, ↓reduceIte, hL.lE] at hpc1
    exact done st1 (by rw [show n = i + 1 by omega]; exact T1) K1 hpc1
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, hL.next] at hpc1
    refine next st1 ⟨T1, ?_, ?_, (hkeep L.fr (.tail _ List.mem_cons_self)).trans hfr, K1, by omega⟩ hpc1
    · rw [hm1.regs _ _ hcurD]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 k) (st.data.regs.get64 L.cur) = _
      rw [hcur, w_succ]
    · rw [hm1.regs _ _ hcntD]
      show BinOp.apply .sub .W64 (st.data.regs.get64 L.cnt) (BitVec.ofNat 64 1) = _
      rw [hcnt, sub1_ofNat (by omega) (by omega), show n - i - 1 = n - (i + 1) by omega]

include V P hdk hSf hfree hL hpfx hW hbk hn in
/-- **Element `i`**: its buffer freed if its capacity is not zero; on to element `i + 1`, or the
end after the last. -/
theorem Loop.step {i : Nat} {st : MachineState} (I : Loop.AtK L F rt S σ all m0 mp kv L0 k bk w0 n d0 i st)
    (hpc : st.pc = Host.addrOf L.kA) {R : MachineState → Prop}
    (next : ∀ st', Loop.AtK L F rt S σ all m0 mp kv L0 k bk w0 n d0 (i + 1) st' → st'.pc = Host.addrOf L.kA →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', Tail F rt S σ all m0 mp (d0 ++ ups bk n) st' →
      Keep F m0 L.ks kv L0 st' → st'.pc = Host.addrOf L.kE → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hi := I.lt
  have T := I.tail
  obtain ⟨B, hBa, hBd, hBw⟩ := hW i hi
  have hpi : d0 ++ ups bk (i + 1) <+: all :=
    ((List.prefix_append_right_inj d0).mpr (ups_prefix _ hi)).trans hpfx
  have hBd' : B ∉ d0 ++ ups bk i := fun h ↦
    hBd (((List.prefix_append_right_inj d0).mpr (ups_prefix _ hi.le)).subset h)
  have hBd1 : B ∉ d0 ++ ups bk (i + 1) := fun h ↦
    hBd (((List.prefix_append_right_inj d0).mpr (ups_prefix _ hi)).subset h)
  have hBnw : NoWrap (Loop.wk k w0 i) 16 := hBw.noWrap (V.blk hBa).2.2
  -- The element's capacity and buffer, as at the entry, until `B` is given back.
  have hw0 : ∀ (st' : MachineState) (d : List Blk), Tail F rt S σ all m0 mp d st' → B ∉ d →
      wordOf st'.data.dmem (Loop.wk k w0 i + BitVec.ofNat 64 0) 8 = fieldOf m0.dmem (Loop.wk k w0 i) 0 :=
    fun st' d T' hb ↦ T'.wordOf_blk V P hBa hb ((within_add hBnw (o := 0) (n := 8) (by omega) (by decide)).trans hBw)
  have hw8 : ∀ (st' : MachineState) (d : List Blk), Tail F rt S σ all m0 mp d st' → B ∉ d →
      wordOf st'.data.dmem (Loop.wk k w0 i + BitVec.ofNat 64 8) 8 = fieldOf m0.dmem (Loop.wk k w0 i) 1 :=
    fun st' d T' hb ↦ T'.wordOf_blk V P hBa hb ((within_add hBnw (o := 8) (n := 8) (by omega) (by decide)).trans hBw)
  -- `A`: the capacity tested.
  obtain ⟨SA, hxA, hmA, hkA⟩ := hL.xA
  have hk0 := T.kept P
  have hwf1 : (FE F m0 st.data [(Loop.wk k w0 i, 16)]
      (Host.addrOf (L.kA + L.bA.length + L.bB.length)).toBitVec).WF :=
    wf1 ⟨V.frm_mapped hk0, V.frm_noWrap⟩ (V.area_blk hk0 hBa hBd' hBw (Nat.succ_pos 15))
  have hm1 : Match (FE F m0 st.data [(Loop.wk k w0 i, 16)]
      (Host.addrOf (L.kA + L.bA.length + L.bB.length)).toBitVec) (curS (F.P + 16) L.cur L.fr) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨T.rsp.trans frm8.symm, I.cur, I.fr, trivial⟩ trivial trivial trivial
  refine T.test hdk hL.hA hxA hwf1 hm1 rfl hmA ⟨(hkA .rsp List.mem_cons_self).1,
    (hkA .rsp List.mem_cons_self).2⟩ hpc fun st1 T1 hm1' hd1 hpc1 ↦ ?_
  have hkeep1 : ∀ r ∈ .rsp :: L.cur :: L.cnt :: L.fr :: L.ks, st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ reg_kept hm1 hm1' (hkA r hr).1 (hkA r hr).2
  have hcap : capZ.eval (FE F m0 st.data [(Loop.wk k w0 i, 16)]
      (Host.addrOf (L.kA + L.bA.length + L.bB.length)).toBitVec) = decide (fieldOf m0.dmem (Loop.wk k w0 i) 0 = 0) := by
    show CmpOp.apply .eq .W64 ((FE F m0 st.data [(Loop.wk k w0 i, 16)]
      (Host.addrOf (L.kA + L.bA.length + L.bB.length)).toBitVec).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, hw0 st _ T hBd']
  rw [hcap] at hpc1
  have hcur1 := (hkeep1 L.cur (.tail _ List.mem_cons_self)).trans I.cur
  have hcnt1 := (hkeep1 L.cnt (.tail _ (.tail _ List.mem_cons_self))).trans I.cnt
  have hfr1 := (hkeep1 L.fr (.tail _ (.tail _ (.tail _ List.mem_cons_self)))).trans I.fr
  have K1 : Keep F m0 L.ks kv L0 st1 :=
    ⟨fun r hr ↦ (hkeep1 r (mem4 hr)).trans (I.keep.1 r hr), fun a ha ↦ by rw [hd1]; exact I.keep.2 a ha⟩
  by_cases h0 : fieldOf m0.dmem (Loop.wk k w0 i) 0 = 0
  · -- No buffer: on to `D`.
    simp only [h0, decide_true, ↓reduceIte, hL.lD] at hpc1
    have hbl : bk i = [] := (hbk i hi).1 h0
    refine Loop.stepD V P hdk hL hn (i := i) ?_ hcur1 hcnt1 hfr1 K1 hi hpc1 next done
    rw [ups_succ, hbl, List.append_nil]
    exact T1
  -- `B`: the buffer freed.
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  obtain ⟨SB, hxB, hmB, hrspB, hkeepB, hrdiB⟩ := hL.xB
  have hk1 := T1.kept P
  have hwf2 : (FE F m0 st1.data [(Loop.wk k w0 i, 16)]
      (Host.addrOf (L.kA + L.bA.length + L.bB.length)).toBitVec).WF :=
    wf1 ⟨V.frm_mapped hk1, V.frm_noWrap⟩ (V.area_blk hk1 hBa hBd' hBw (Nat.succ_pos 15))
  have hm2 : Match (FE F m0 st1.data [(Loop.wk k w0 i, 16)]
      (Host.addrOf (L.kA + L.bA.length + L.bB.length)).toBitVec) (curS (F.P + 16) L.cur L.fr) st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨T1.rsp.trans frm8.symm, hcur1, hfr1, trivial⟩ trivial trivial trivial
  obtain ⟨s, hbl⟩ := (hbk i hi).2 h0
  have hp : d0 ++ ups bk i ++
      (BitVec.ofNat 64 (fieldOf m0.dmem (Loop.wk k w0 i) 1), s) :: [] <+: all := by
    rw [← hbl, List.append_assoc, ← ups_succ]
    exact hpi
  refine T1.call V P hdk hSf hfree hL.hB hxB hwf2 rfl hm2 rfl rfl hmB hrspB hkeepB hrdiB ?_ hpc1 hp
    fun st3 T3 hpc3 hsv hloc ↦ ?_
  · show (FE F m0 st1.data [(Loop.wk k w0 i, 16)] _).load 1 8 8 = _
    rw [load_rest (r := 0) rfl, hw8 st1 _ T1 hBd']
  rw [List.append_assoc, ← hbl, ← ups_succ] at T3
  have hsv' : ∀ r ∈ L.cur :: L.cnt :: L.fr :: L.ks, st3.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ hsv r (hL.saved r hr)
  -- `C`: on to `D`.
  obtain ⟨SC, hxC, hmC, hkC⟩ := hL.xC
  have hk3 := T3.kept P
  have hwf3 : (FE F m0 st3.data [] 0).WF := wf0 ⟨V.frm_mapped hk3, V.frm_noWrap⟩
  have hm3 : Match (FE F m0 st3.data [] 0) (frS (F.P + 16)) st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨T3.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  refine T3.jump hdk hL.hC hxC hwf3 hm3 rfl hmC ⟨(hkC .rsp List.mem_cons_self).1,
    (hkC .rsp List.mem_cons_self).2⟩ hpc3 fun st4 T4 hm4 hd4 hpc4 ↦ ?_
  rw [hL.lD] at hpc4
  have hk4 : ∀ r ∈ .rsp :: L.cur :: L.cnt :: L.fr :: L.ks, st4.data.regs.get64 r = st3.data.regs.get64 r :=
    fun r hr ↦ reg_kept hm3 hm4 (hkC r hr).1 (hkC r hr).2
  have hreg : ∀ r ∈ L.cur :: L.cnt :: L.fr :: L.ks, st4.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ (hk4 r (.tail _ hr)).trans (hsv' r hr)
  refine Loop.stepD V P hdk hL hn (i := i) T4 ((hreg L.cur List.mem_cons_self).trans hcur1)
    ((hreg L.cnt (.tail _ List.mem_cons_self)).trans hcnt1)
    ((hreg L.fr (.tail _ (.tail _ List.mem_cons_self))).trans hfr1)
    ⟨fun r hr ↦ (hreg r (.tail _ (.tail _ (.tail _ hr)))).trans (K1.1 r hr),
      fun a ha ↦ by rw [hd4, hloc a ha]; exact K1.2 a ha⟩ hi hpc4 next done

include V P hdk hSf hfree hL hpfx hW hbk hn in
/-- **The loop**, from element `i` on: every element's blocks given back, at the end. -/
theorem Loop.runK : ∀ N i st, n - i = N → Loop.AtK L F rt S σ all m0 mp kv L0 k bk w0 n d0 i st →
    st.pc = Host.addrOf L.kA → ∀ {R : MachineState → Prop},
    (∀ st', Tail F rt S σ all m0 mp (d0 ++ ups bk n) st' →
      Keep F m0 L.ks kv L0 st' → st'.pc = Host.addrOf L.kE → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro i st hN I hpc R done
  exact Loop.step V P hdk hSf hfree hL hpfx hW hbk hn I hpc
    (fun st' I' hpc' ↦ ih (n - (i + 1)) (by have := I.lt; omega) (i + 1) st' rfl I' hpc' done) done

end

omit [Host] in
/-- An element's blocks `Loop.bl sz`: none for a capacity `0`, else the buffer. -/
theorem Loop.bl_cases (d : DataMem) (sz : Nat) (w0 : BitVec 64) (i : Nat) :
    (fieldOf d (Loop.wk 32 w0 i) 0 = 0 → Loop.bl d sz w0 i = []) ∧
    (fieldOf d (Loop.wk 32 w0 i) 0 ≠ 0 →
      ∃ s, Loop.bl d sz w0 i = [(BitVec.ofNat 64 (fieldOf d (Loop.wk 32 w0 i) 1), s)]) :=
  ⟨fun h ↦ ite_eq_left h, fun h ↦ ⟨_, ite_eq_right h⟩⟩

section
variable (V : Pre F rt S σ objs all m0) (P : Pushed F rt S σ m0 mp) (hdk : DfKept)
  (hSf : Sf ≤ S) (hfree : FreeSpec rt Sf) {L : Loop} (hL : L.Ok F)
  {kv : Reg64 → BitVec 64} {L0 : BitVec 64 → Option UInt8}
  {sz : Nat} {w0 : BitVec 64} {n : Nat} {d0 : List Blk}
  (hpfx : d0 ++ ups (Loop.bl m0.dmem sz w0) n <+: all)
  (hW : ∀ i < n, ∃ B ∈ all, B ∉ d0 ++ ups (Loop.bl m0.dmem sz w0) n ∧ Within (Loop.w w0 i) 16 B.1 B.2)
  (hn : n < 2 ^ 64)

include V P hdk hSf hfree hL hpfx hW hn in
/-- **The loop**, elements `32` bytes apart, their buffers `vecBlock sz`: `Loop.runK`. -/
theorem Loop.run : ∀ N i st, n - i = N → Loop.At L F rt S σ all m0 mp kv L0 sz w0 n d0 i st →
    st.pc = Host.addrOf L.kA → ∀ {R : MachineState → Prop},
    (∀ st', Tail F rt S σ all m0 mp (d0 ++ ups (Loop.bl m0.dmem sz w0) n) st' →
      Keep F m0 L.ks kv L0 st' → st'.pc = Host.addrOf L.kE → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st :=
  Loop.runK V P hdk hSf hfree hL hpfx hW (fun i _ ↦ Loop.bl_cases m0.dmem sz w0 i) hn

end

end

end ProverX64V3Clmul.Shim.Drop
