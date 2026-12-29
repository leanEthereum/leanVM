module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Cols.Bytes
public import ProverAsm.Bus.X64.LayoutTables.ContractForm
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `cols`: the loops' invariants and the facts of the precondition

`PO j i`, at the outer head of name `j` before column `i`: the columns before `i` are not name `j`, the names' words
(`Names`), the current name's (`Cur`), the indices found so far (`Found`), column `i`'s `&str` at region 2.
`PI j i k`, at the inner head, adds column `i`'s length and pointer, the shorter length, the bytes below `k` equal.
`PD` after the last name: every index found. Each keeps memory as at the entry off the scratch stack.

From `ColsPre`: the ranges it names apart from the result and off the stack (`pre_cs`, `pre_ns`, `pre_col`,
`pre_name`), each `&str`'s words and bytes (`strs_at`); memory off the frame as at the entry at each cut, whose
writes are the frame's (`keep`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- Name `j`, `""` past the end. -/
abbrev nameAt (ns : List String) (j : Nat) : String := ns.getD j ""

section
variable (S : Nat) (cs ns : List String) (pc pn : List (BitVec 64)) (m0 : MachineData)

/-- Each name's pointer and length, ghosts `40 + 2 j` and `41 + 2 j`. -/
def Names (g : Nat → BitVec 64) : Prop :=
  ∀ j < ns.length, g (40 + 2 * j) = pn.getD j 0 ∧ g (41 + 2 * j) = BitVec.ofNat 64 (nameAt ns j).utf8ByteSize

/-- Name `j` current: its pointer and length, ghosts 28 and 29. -/
def Cur (j : Nat) (g : Nat → BitVec 64) : Prop :=
  g 28 = pn.getD j 0 ∧ g 29 = BitVec.ofNat 64 (nameAt ns j).utf8ByteSize

/-- The names before `j` found: name `j'`'s index, ghost `30 + j'`. -/
def Found (j : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ j' < j, g (30 + j') = BitVec.ofNat 64 (colIndex cs (nameAt ns j'))

/-- **At the outer head** of name `j`, before column `i`. -/
def PO (j i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = m0.df ∧ j < ns.length ∧ i < cs.length ∧ g 20 = BitVec.ofNat 64 i ∧ g 25 = off (reg m0 .rdx) (16 * i) ∧
    (∀ i' < i, colAt cs i' ≠ nameAt ns j) ∧ Names ns pn g ∧ Cur ns pn j g ∧ Found cs ns j g ∧
    SameOutside m0.dmem d.dmem (scratch m0 S)

/-- **At the inner head** of name `j`, column `i`, before byte `k`. -/
def PI (j i k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PO S cs ns pn m0 j i g d ∧ g 21 = BitVec.ofNat 64 (colAt cs i).utf8ByteSize ∧ g 22 = pc.getD i 0 ∧
    g 23 = BitVec.ofNat 64 k ∧ g 24 = BitVec.ofNat 64 (min (colAt cs i).utf8ByteSize (nameAt ns j).utf8ByteSize) ∧
    g 26 = g 22 + g 23 ∧ g 27 = g 28 + g 23 ∧ k < min (colAt cs i).utf8ByteSize (nameAt ns j).utf8ByteSize ∧
    ∀ t < k, (bytes (colAt cs i))[t]? = (bytes (nameAt ns j))[t]?

/-- **After the last name**: every index found. -/
def PD (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = m0.df ∧ Found cs ns ns.length g ∧ SameOutside m0.dmem d.dmem (scratch m0 S)

end

/-! ## Ranges -/

theorem apart_sub {b c : BitVec 64} {nb nc o l : Nat} (h : Apart b nb c nc) (hnw : NoWrap b nb)
    (hol : o + l ≤ nb) (hl : 0 < l) : Apart (b + BitVec.ofNat 64 o) l c nc := by
  unfold Apart at h ⊢
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem nowrap_sub {b : BitVec 64} {nb o l : Nat} (hnw : NoWrap b nb) (hol : o + l ≤ nb) (hl : 0 < l) :
    NoWrap (b + BitVec.ofNat 64 o) l := by
  unfold NoWrap at hnw ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem offStack_sub {m : MachineData} {S : Nat} {b : BitVec 64} {nb o l : Nat} (h : OffStack m S b nb)
    (hol : o + l ≤ nb) (hl : 0 < l) : OffStack m S (b + BitVec.ofNat 64 o) l :=
  ⟨nowrap_sub h.1 hol hl, apart_sub h.2 h.1 hol hl⟩

theorem apart_comm {b c : BitVec 64} {nb nc : Nat} (h : Apart b nb c nc) : Apart c nc b nb := Or.symm h

/-- A range off the stack is apart from a frame of `fsz ≤ S` bytes below the return address and it. -/
theorem off_frame {m : MachineData} {S fsz : Nat} (hst : StackOk m S) (hfs : fsz ≤ S) {b : BitVec 64} {nb : Nat}
    (h : OffStack m S b nb) : Apart b nb (rspOf m - BitVec.ofNat 64 fsz) (fsz + 8) := by
  obtain ⟨hS0, -, -⟩ := hst
  obtain ⟨hnw, hap⟩ := h
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [rsp_sub hS0] at hap
  rw [rsp_sub (by omega)]
  omega

/-- A byte of a range apart from the frame is not on it. -/
theorem not_frame {b c : BitVec 64} {nb nc : Nat} (h : Apart b nb c nc) (hnw : NoWrap b nb) (hnc : NoWrap c nc)
    {i : Nat} (hi : i < nb) : ¬InRange c nc (b + BitVec.ofNat 64 i) := fun hin => by
  unfold NoWrap at hnw hnc
  rw [inRange_iff hnc, toNat_add_ofNat _ _ (by omega)] at hin
  unfold Apart at h
  omega

theorem getD_eq {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x : α) : l.getD i x = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## The precondition's ranges -/

section
variable {S : Nat} {cs ns : List String} {pc pn : List (BitVec 64)} {m0 : MachineData}

theorem strs_mem {a : BitVec 64} {xs : List String} {ps : List (BitVec 64)} (hl : ps.length = xs.length) {i : Nat}
    (hi : i < xs.length) : (ps.getD i 0, (colAt xs i).utf8ByteSize) ∈ strsRegions a xs ps := by
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(ps[i]'(by omega), xs[i]), ?_, ?_⟩)
  · rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  · simp [colAt, hi, show i < ps.length by omega]

/-- **A range the precondition names**: apart from the result, off the stack. -/
theorem pre_range (hpre : ColsPre S cs ns pc pn m0) {q : BitVec 64 × Nat}
    (hq : q ∈ strsRegions (reg m0 .rsi) ns pn ++ strsRegions (reg m0 .rdx) cs pc) :
    Apart q.1 q.2 (reg m0 .rdi) (8 * ns.length) ∧ OffStack m0 S q.1 q.2 :=
  hpre.2.2.2.2.2.2.2 q hq

theorem pre_cs (hpre : ColsPre S cs ns pc pn m0) :
    Apart (reg m0 .rdx) (16 * cs.length) (reg m0 .rdi) (8 * ns.length) ∧
      OffStack m0 S (reg m0 .rdx) (16 * cs.length) :=
  pre_range hpre (List.mem_append_right _ (List.mem_cons_self ..))

theorem pre_ns (hpre : ColsPre S cs ns pc pn m0) :
    Apart (reg m0 .rsi) (16 * ns.length) (reg m0 .rdi) (8 * ns.length) ∧
      OffStack m0 S (reg m0 .rsi) (16 * ns.length) :=
  pre_range hpre (List.mem_append_left _ (List.mem_cons_self ..))

theorem pre_col (hpre : ColsPre S cs ns pc pn m0) {i : Nat} (hi : i < cs.length) :
    Apart (pc.getD i 0) (colAt cs i).utf8ByteSize (reg m0 .rdi) (8 * ns.length) ∧
      OffStack m0 S (pc.getD i 0) (colAt cs i).utf8ByteSize :=
  pre_range hpre (List.mem_append_right _ (strs_mem hpre.2.2.1.1 hi))

theorem pre_name (hpre : ColsPre S cs ns pc pn m0) {j : Nat} (hj : j < ns.length) :
    Apart (pn.getD j 0) (nameAt ns j).utf8ByteSize (reg m0 .rdi) (8 * ns.length) ∧
      OffStack m0 S (pn.getD j 0) (nameAt ns j).utf8ByteSize :=
  pre_range hpre (List.mem_append_left _ (strs_mem hpre.2.1.1 hj))

/-- A table of `&str`s, entry `i`: its pointer and length, the bytes there. -/
theorem strs_at {d : DataMem} {a : BitVec 64} {xs : List String} {ps : List (BitVec 64)} (h : StrsAt d a xs ps)
    {i : Nat} (hi : i < xs.length) :
    UsizeAt d (off a (16 * i)) (ps.getD i 0).toNat ∧ UsizeAt d (off a (16 * i + 8)) (colAt xs i).utf8ByteSize ∧
      BytesAt d (ps.getD i 0) (bytes (colAt xs i)) := by
  have hi' : i < ps.length := by rw [h.1]; exact hi
  obtain ⟨h1, h2, h3⟩ := h.2 i hi hi'
  rw [getD_eq hi', colAt_eq hi]
  exact ⟨h1, h2, h3⟩

/-- The `&str`s' table is `16 n` bytes of data memory. -/
theorem strs_mapped {d : DataMem} {a : BitVec 64} {xs : List String} {ps : List (BitVec 64)} (h : StrsAt d a xs ps) :
    Mapped d a (16 * xs.length) := fun t ht => by
  obtain ⟨u1, u2, -⟩ := strs_at h (i := t / 16) (by omega)
  rcases Nat.lt_or_ge (t % 16) 8 with hl | hl
  · have := bytes_of_usizeAt u1 (t % 16) hl
    rw [off, addr_add, show 16 * (t / 16) + t % 16 = t by omega] at this
    rw [this]; rfl
  · have := bytes_of_usizeAt u2 (t % 16 - 8) (by omega)
    rw [off, addr_add, show 16 * (t / 16) + 8 + (t % 16 - 8) = t by omega] at this
    rw [this]; rfl

theorem bytes_mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) : Mapped d a bs.length :=
  fun t ht => by rw [h t ht]; rfl

end

/-! ## Memory at a cut -/

section
variable [Host] {k fsz : Nat} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 fsz NoOut NoH c P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **A byte off the frame** of data memory at the entry is as at the entry, at a cut whose writes are the
frame's. -/
theorem keep (hA : At2 k m0 fsz NoOut NoH c P g st) (hd : c.dirty = [(0, 0, fsz)])
    (h0 : c.rs[0]? = some (17, fsz + 8)) {S : Nat} (hst : StackOk m0 S) (hfs : fsz ≤ S) {a : BitVec 64}
    (hs : (m0.dmem.get? a).isSome) (hf : ¬InRange (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [hd, List.mem_singleton] at hq
    subst hq
    have hb' : (c.regions g)[0]? = some (b, sz) := hb
    rw [Cut.regions_get, h0] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA] at h1 h2
    simp only at h1 h2
    obtain ⟨hS0, hS1, -⟩ := hst
    have hnw : (rspOf m0 - BitVec.ofNat 64 fsz).toNat + (fsz + 8) ≤ 2 ^ 64 := by
      rw [rsp_sub (by omega)]
      omega
    exact hf ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)
  · exact h
  · exact h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at hs
    cases hs

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
