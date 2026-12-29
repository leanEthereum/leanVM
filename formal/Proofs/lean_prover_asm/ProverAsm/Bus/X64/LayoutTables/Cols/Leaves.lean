module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Inv

/-!
# `cols`: the leaves of the walks

The walks of every copy of the loops have the same leaves, the same tests in the same order (the conditions are
listed last first):

- from an outer head: the shorter length not `0`, into the inner loop (`o_in`); the shorter length `0` and the
  lengths both `0`, a match (`o_hit`, `o_hitD` after the last name); else a miss, on to column `i + 1` (`o_miss`) or
  past the last column (`o_last`, refuted: every name is a column);
- from an inner head: byte `k` equal and `k + 1` not the shorter length, round the loop (`i_more`); byte `k` differs,
  a match refuted (`i_hitK`: `k` is below both lengths), a miss (`i_missK`, `i_lastK`); byte `k` equal and the last,
  the bytes matched to the shorter length: a match (`i_hit`, `i_hitD`) or a miss (`i_miss`, `i_last`).

`OOut` and `IOut` are where a walk from an outer or an inner head ends.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The tests -/

/-- `testq` of the shorter length. -/
abbrev zeroC : SBool := .cmp .eq .W64 (.bin .and .W64 minO minO) (.lit 0)

/-- The test after no compare: the name's length and the column's both `0`. -/
abbrev foundOC : SBool := .cmp .eq .W64 (.bin .or .W64 (.bin .xor .W64 (.lit 0) (.var 29)) (.load 2 8 8)) (.lit 0)

/-- The test after a compare of `R` bytes. -/
abbrev foundC (R : Sym) : SBool :=
  .cmp .eq .W64 (.bin .or .W64 (.bin .xor .W64 R (.var 29)) (.bin .xor .W64 (.var 21) R)) (.lit 0)

/-- Column `i + 1` not past the last. -/
abbrev loopC : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.var 20) (.lit 1)) (.var 2))

/-- Byte `k + 1` not the shorter length. -/
abbrev contC : SBool := .not (.cmp .eq .W64 (.var 24) (.bin .add .W64 (.var 23) (.lit 1)))

/-- Byte `k` of the column and of the name differ. -/
abbrev byteC : SBool := .not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 2 0 1)) (.load 3 0 1))

/-- The outer loop's test with the other branch taken (`je` to the panic). -/
theorem loop_pos [Kraken.Labels] {env : Env} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 20) (.lit 1)) (.var 2)).eval env = b) : loopC.eval env = !b := by
  show (!_) = !b
  rw [h]

/-- The test after a compare with the other branch taken (`jne` to the miss). -/
theorem found_neg [Kraken.Labels] {env : Env} {R : Sym} {b : Bool} (h : (SBool.not (foundC R)).eval env = b) :
    (foundC R).eval env = !b := by
  rw [← h]
  show _ = (!!_)
  rw [Bool.not_not]

section
variable [Host] (k fsz S : Nat) (m0 : MachineData) (cs ns : List String) (pc pn : List (BitVec 64))

/-- **Where a walk from an outer head ends**: the inner head at byte `0`, the outer head at column `i + 1`, or the
next cut `Nx` (the next name's outer head or the stores). -/
def OOut (O I Nx : Cut2) (PNx : (Nat → BitVec 64) → MachineData → Prop) (j i : Nat) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 fsz NoOut NoH I (PI S cs ns pc pn m0 j i 0) g st) ∨
    (∃ g, At2 k m0 fsz NoOut NoH O (PO S cs ns pn m0 j (i + 1)) g st) ∨ ∃ g, At2 k m0 fsz NoOut NoH Nx PNx g st

/-- **Where a walk from an inner head ends**: the inner head at byte `k + 1`, the outer head at column `i + 1`, or
the next cut. -/
def IOut (O I Nx : Cut2) (PNx : (Nat → BitVec 64) → MachineData → Prop) (j i kk : Nat) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 fsz NoOut NoH I (PI S cs ns pc pn m0 j i (kk + 1)) g st) ∨
    (∃ g, At2 k m0 fsz NoOut NoH O (PO S cs ns pn m0 j (i + 1)) g st) ∨ ∃ g, At2 k m0 fsz NoOut NoH Nx PNx g st

end

section
variable [Host] {k S fsz n : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {j i kk : Nat}
  {pcA pcB : Nat} {rA rB : List (Reg64 × Sym)} {wA wB : List Write} {O I Nx : Cut2}
  {PNx : (Nat → BitVec 64) → MachineData → Prop}

omit [Host] in
/-- The columns' count, RCX at the entry. -/
theorem rcx_len (hpre : ColsPre S cs ns pc pn m0) : reg m0 .rcx = BitVec.ofNat 64 cs.length := by
  rw [← hpre.2.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- A miss: column `i` is not name `j`, from the compare's result and the test after it. -/
theorem miss_of {s t : String} {r : Nat} (hres : Res (bytes s) (bytes t) r)
    (hT : ¬(r = s.utf8ByteSize ∧ r = t.utf8ByteSize)) : s ≠ t := fun h => hT ((str_iff hres).mpr h)

omit [Host] in
/-- **Past the last column**: refuted, name `j` is a column. -/
theorem last_false {d : MachineData} (hpre : ColsPre S cs ns pc pn m0) (hP : PO S cs ns pn m0 j i g d)
    (hne : colAt cs i ≠ nameAt ns j) (hlast : i + 1 = cs.length) : False := by
  obtain ⟨-, hj, -, -, -, hmiss, -⟩ := hP
  refine miss_all (hpre.2.2.2.2.1 _ (List.getElem_mem (l := ns) hj)) fun i' hi' => ?_
  rw [← colAt_eq hj]
  rcases Nat.lt_or_ge i' i with h | h
  · exact hmiss i' h
  · rw [show i' = i by omega]; exact hne

/-- The memory off the scratch stack after a leaf from an outer head. -/
theorem sameO {B : Cut2} {σ : List (Nat × Sym)} (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S)
    (hA : At2 k m0 fsz NoOut NoH (oCut n fsz pcA rA wA) (PO S cs ns pn m0 j i) g st)
    (hm : Match ((oCut n fsz pcA rA wA).envAt k g st.data) Sy st'.data)
    (hok : edgeOk2 σ (oCut n fsz pcA rA wA) B 2 Sy [(0, 0, fsz)] = true) :
    SameOutside m0.dmem st'.data.dmem (scratch m0 S) :=
  same_leaf hpre.1 hfs hA rfl hA.p.2.2.2.2.2.2.2.2.2 hm (edgeOk2_within hok)

/-- The memory off the scratch stack after a leaf from an inner head. -/
theorem sameI {B : Cut2} {σ : List (Nat × Sym)} (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S)
    (hA : At2 k m0 fsz NoOut NoH (iCut n fsz pcA rA wA) (PI S cs ns pc pn m0 j i kk) g st)
    (hm : Match ((iCut n fsz pcA rA wA).envAt k g st.data) Sy st'.data)
    (hok : edgeOk2 σ (iCut n fsz pcA rA wA) B 2 Sy [(0, 0, fsz)] = true) :
    SameOutside m0.dmem st'.data.dmem (scratch m0 S) :=
  same_leaf hpre.1 hfs hA rfl hA.p.1.2.2.2.2.2.2.2.2.2 hm (edgeOk2_within hok)

/-! ## From an outer head -/

section
variable (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n)
  (hA : At2 k m0 fsz NoOut NoH (oCut n fsz pcA rA wA) (PO S cs ns pn m0 j i) g st)
  (hm : Match ((oCut n fsz pcA rA wA).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + pcB))
include hpre hfs hn hA hm hpc

omit hn hm hpc in
/-- The column's length and the name's at an outer head, and the test after no compare. -/
theorem o_found (hz : zeroC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true) {bb : Bool}
    (hT : foundOC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = bb) :
    bb = true ↔ colAt cs i = nameAt ns j := by
  obtain ⟨-, hl8⟩ := hdr_loads hpre hfs hA
  obtain ⟨-, hj, hi, -, -, -, -, hC, -⟩ := hA.p
  obtain ⟨hlc, hln, -⟩ := lens_lt hpre hi hj
  have hmin := (zero_min hz (minO_eval hl8 hC.2 hlc hln) (by omega)).mp rfl
  rw [found_O hT hl8 hC.2 hlc hln]
  exact str_iff (res_O (by rw [bytes_length, bytes_length]; exact hmin))

/-- **Into the inner loop.** -/
theorem o_in (hok : edgeOk2 σOI (oCut n fsz pcA rA wA) (iCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((oCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered σOI [] (oCut n fsz pcA rA wA) (iCut n fsz pcB rB wB)) = true)
    (hz : zeroC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = false) :
    OOut k fsz S m0 cs ns pc pn (oCut n fsz pcA rA wA) (iCut n fsz pcB rB wB) Nx PNx j i st' := by
  obtain ⟨hl0, hl8⟩ := hdr_loads hpre hfs hA
  obtain ⟨-, hj, hi, -, -, -, -, hC, -⟩ := hA.p
  obtain ⟨hlc, hln, -⟩ := lens_lt hpre hi hj
  have hmin := zero_min hz (minO_eval hl8 hC.2 hlc hln) (by omega)
  exact .inl ⟨_, to_I hpre hfs hn hA hm hpc hok hcov
    (pi_OI hpre hA.p hm.df (sameO hpre hfs hA hm hok) hl0 hl8 fun h => Bool.false_ne_true (hmin.mpr h))⟩

/-- **A match, then the next name.** -/
theorem o_hit (hok : edgeOk2 (σFound j) (oCut n fsz pcA rA wA) (oCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((oCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered (σFound j) [] (oCut n fsz pcA rA wA) (oCut n fsz pcB rB wB)) = true)
    (hT : foundOC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hz : zeroC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true) (hj1 : j + 1 < n) (hn10 : n ≤ 10) :
    OOut k fsz S m0 cs ns pc pn (oCut n fsz pcA rA wA) I (oCut n fsz pcB rB wB) (PO S cs ns pn m0 (j + 1) 0) j i st' :=
  .inr (.inr ⟨_, to_O hpre hfs hn hA hm hpc hok hcov (po_found hA.p hm.df (sameO hpre hfs hA hm hok)
    ((o_found hpre hfs hA hz hT).mp rfl) (by omega) (by omega) (hA.fixed.regs .rdx))⟩)

/-- **A match of the last name, then the stores.** -/
theorem o_hitD (hok : edgeOk2 (σDone j) (oCut n fsz pcA rA wA) (dCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((oCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered (σDone j) [] (oCut n fsz pcA rA wA) (dCut n fsz pcB rB wB)) = true)
    (hT : foundOC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hz : zeroC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true) (hj1 : j + 1 = n) :
    OOut k fsz S m0 cs ns pc pn (oCut n fsz pcA rA wA) I (dCut n fsz pcB rB wB) (PD S cs ns m0) j i st' :=
  .inr (.inr ⟨_, to_D hA hm hpc hok hcov (pd_done hA.p hm.df (sameO hpre hfs hA hm hok)
    ((o_found hpre hfs hA hz hT).mp rfl) (by omega))⟩)

/-- **A miss, then column `i + 1`.** -/
theorem o_miss (hok : edgeOk2 σLoop (oCut n fsz pcA rA wA) (oCut n fsz pcA rA wA) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((oCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered σLoop [] (oCut n fsz pcA rA wA) (oCut n fsz pcA rA wA)) = true)
    (hL : loopC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hT : foundOC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hz : zeroC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true) (hpcA : pcB = pcA) :
    OOut k fsz S m0 cs ns pc pn (oCut n fsz pcA rA wA) I Nx PNx j i st' := by
  subst hpcA
  obtain ⟨-, -, hi, h20, -⟩ := hA.p
  have hne : colAt cs i ≠ nameAt ns j := fun h =>
    Bool.false_ne_true ((o_found hpre hfs hA hz hT).mpr h)
  have hlt := (loop_t hL h20 ((hA.fixed.regs .rcx).trans (rcx_len hpre)) (lens_lt hpre hi hA.p.2.1).2.2 hi).mp rfl
  exact .inr (.inl ⟨_, to_O hpre hfs hn hA hm hpc hok hcov
    (po_loop hA.p hm.df (sameO hpre hfs hA hm hok) hne (by omega) (hA.fixed.regs .rdx))⟩)

omit hn hm hpc in
/-- **Past the last column**: refuted. -/
theorem o_last (hL : loopC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hT : foundOC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hz : zeroC.eval ((oCut n fsz pcA rA wA).envAt k g st.data) = true) : False := by
  obtain ⟨-, -, hi, h20, -⟩ := hA.p
  have hne : colAt cs i ≠ nameAt ns j := fun h =>
    Bool.false_ne_true ((o_found hpre hfs hA hz hT).mpr h)
  have hlast := (loop_t hL h20 ((hA.fixed.regs .rcx).trans (rcx_len hpre)) (lens_lt hpre hi hA.p.2.1).2.2 hi).not.mp
    Bool.false_ne_true
  exact last_false hpre hA.p hne (by omega)

end

/-! ## From an inner head -/

section
variable (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n)
  (hA : At2 k m0 fsz NoOut NoH (iCut n fsz pcA rA wA) (PI S cs ns pc pn m0 j i kk) g st)
  (hm : Match ((iCut n fsz pcA rA wA).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + pcB))
include hpre hfs hA

/-- Byte `k` at an inner head, and the test on it. -/
theorem i_byte {bb : Bool} (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = bb) :
    bb = true ↔ (bytes (colAt cs i))[kk]? ≠ (bytes (nameAt ns j))[kk]? := by
  obtain ⟨x, y, hx, hy, h2, h3⟩ := byte_loads hpre hfs hA
  rw [byte_t hb h2 h3, hx, hy, ne_eq, ne_eq, Option.some.injEq]

omit hfs in
/-- The test after the compare of `R` bytes, `R` the value `r`. -/
theorem i_found {R : Sym} {r : Nat} (hR : R.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = BitVec.ofNat 64 r)
    (hr : r ≤ kk + 1) (hres : Res (bytes (colAt cs i)) (bytes (nameAt ns j)) r) {bb : Bool}
    (hT : (foundC R).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = bb) :
    bb = true ↔ colAt cs i = nameAt ns j := by
  obtain ⟨⟨-, hj, hi, -, -, -, -, hC, -⟩, h21, -, -, -, -, -, hk, -⟩ := hA.p
  obtain ⟨hlc, hln, -⟩ := lens_lt hpre hi hj
  rw [found_I R hT hR h21 hC.2 (by omega) hlc hln, str_iff hres]

/-- The compare's result after byte `k` differs. -/
theorem i_resK (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true) :
    Res (bytes (colAt cs i)) (bytes (nameAt ns j)) kk := by
  obtain ⟨-, -, -, -, -, -, -, hk, hpre'⟩ := hA.p
  exact res_k (by rw [bytes_length, bytes_length]; exact hk) hpre' ((i_byte hpre hfs hA hb).mp rfl)

/-- The compare's result after byte `k`, the last, equal. -/
theorem i_resM (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hc : contC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false) :
    Res (bytes (colAt cs i)) (bytes (nameAt ns j)) (kk + 1) ∧
      min (colAt cs i).utf8ByteSize (nameAt ns j).utf8ByteSize = kk + 1 := by
  obtain ⟨⟨-, hj, hi, -⟩, -, -, h23, h24, -, -, hk, hpre'⟩ := hA.p
  obtain ⟨hlc, hln, -⟩ := lens_lt hpre hi hj
  have hm1 : min (colAt cs i).utf8ByteSize (nameAt ns j).utf8ByteSize = kk + 1 := by
    have := (cont_t hc h24 h23 (by omega) hk).not.mp Bool.false_ne_true
    omega
  refine ⟨res_m (by rw [bytes_length, bytes_length]; exact hm1.symm) hpre' ?_, hm1⟩
  have := (i_byte hpre hfs hA hb).not.mp Bool.false_ne_true
  exact not_not.mp this

include hn hm hpc

/-- **Round the inner loop.** -/
theorem i_more (hok : edgeOk2 σII (iCut n fsz pcA rA wA) (iCut n fsz pcA rA wA) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((iCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered σII [] (iCut n fsz pcA rA wA) (iCut n fsz pcA rA wA)) = true)
    (hc : contC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false) (hpcA : pcB = pcA) :
    IOut k fsz S m0 cs ns pc pn O (iCut n fsz pcA rA wA) Nx PNx j i kk st' := by
  subst hpcA
  obtain ⟨⟨-, hj, hi, -⟩, -, -, h23, h24, -, -, hk, -⟩ := hA.p
  obtain ⟨hlc, hln, -⟩ := lens_lt hpre hi hj
  have hne := (cont_t hc h24 h23 (by omega) hk).mp rfl
  have heq := not_not.mp ((i_byte hpre hfs hA hb).not.mp Bool.false_ne_true)
  exact .inl ⟨_, to_I hpre hfs hn hA hm hpc hok hcov (pi_II hA.p hm.df (sameI hpre hfs hA hm hok) heq hne)⟩

omit hn hm hpc in
/-- **A match after byte `k` differs**: refuted, `k` is below both lengths. -/
theorem i_hitK (hT : (foundC (.var 23)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true) : False := by
  have hres := i_resK hpre hfs hA hb
  have heq := (i_found hpre hA (R := .var 23) hA.p.2.2.2.1 (by omega) hres hT).mp rfl
  exact (i_byte hpre hfs hA hb).mp rfl (by rw [heq])

/-- **A miss after byte `k` differs, then column `i + 1`.** -/
theorem i_missK (hok : edgeOk2 σLoop (iCut n fsz pcA rA wA) (oCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((iCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered σLoop [] (iCut n fsz pcA rA wA) (oCut n fsz pcB rB wB)) = true)
    (hL : loopC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hT : (foundC (.var 23)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true) :
    IOut k fsz S m0 cs ns pc pn (oCut n fsz pcB rB wB) I Nx PNx j i kk st' := by
  have hne : colAt cs i ≠ nameAt ns j := fun h => Bool.false_ne_true
    ((i_found hpre hA (R := .var 23) hA.p.2.2.2.1 (by omega) (i_resK hpre hfs hA hb) hT).mpr h)
  obtain ⟨⟨-, hj, hi, h20, -⟩, -⟩ := hA.p
  have hlt := (loop_t hL h20 ((hA.fixed.regs .rcx).trans (rcx_len hpre)) (lens_lt hpre hi hj).2.2 hi).mp rfl
  exact .inr (.inl ⟨_, to_O hpre hfs hn hA hm hpc hok hcov
    (po_loop hA.p.1 hm.df (sameI hpre hfs hA hm hok) hne (by omega) (hA.fixed.regs .rdx))⟩)

omit hn hm hpc in
/-- **Past the last column after byte `k` differs**: refuted. -/
theorem i_lastK (hL : loopC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hT : (foundC (.var 23)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true) : False := by
  have hne : colAt cs i ≠ nameAt ns j := fun h => Bool.false_ne_true
    ((i_found hpre hA (R := .var 23) hA.p.2.2.2.1 (by omega) (i_resK hpre hfs hA hb) hT).mpr h)
  obtain ⟨⟨-, hj, hi, h20, -⟩, -⟩ := hA.p
  have hlast := (loop_t hL h20 ((hA.fixed.regs .rcx).trans (rcx_len hpre)) (lens_lt hpre hi hj).2.2 hi).not.mp
    Bool.false_ne_true
  exact last_false hpre hA.p.1 hne (by omega)

omit hn hm hpc in
/-- The test after the bytes matched to the shorter length. -/
theorem i_foundM {bb : Bool} (hT : (foundC (.var 24)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = bb)
    (hc : contC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false) :
    bb = true ↔ colAt cs i = nameAt ns j := by
  obtain ⟨hres, hm1⟩ := i_resM hpre hfs hA hb hc
  exact i_found hpre hA (R := .var 24) (by rw [← hm1]; exact hA.p.2.2.2.2.1) le_rfl hres hT

/-- **A match, then the next name.** -/
theorem i_hit (hok : edgeOk2 (σFound j) (iCut n fsz pcA rA wA) (oCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((iCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered (σFound j) [] (iCut n fsz pcA rA wA) (oCut n fsz pcB rB wB)) = true)
    (hT : (foundC (.var 24)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hc : contC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false) (hj1 : j + 1 < n) (hn10 : n ≤ 10) :
    IOut k fsz S m0 cs ns pc pn O (iCut n fsz pcA rA wA) (oCut n fsz pcB rB wB) (PO S cs ns pn m0 (j + 1) 0) j i kk
      st' :=
  .inr (.inr ⟨_, to_O hpre hfs hn hA hm hpc hok hcov (po_found hA.p.1 hm.df (sameI hpre hfs hA hm hok)
    ((i_foundM hpre hfs hA hT hc hb).mp rfl) (by omega) (by omega) (hA.fixed.regs .rdx))⟩)

/-- **A match of the last name, then the stores.** -/
theorem i_hitD (hok : edgeOk2 (σDone j) (iCut n fsz pcA rA wA) (dCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((iCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered (σDone j) [] (iCut n fsz pcA rA wA) (dCut n fsz pcB rB wB)) = true)
    (hT : (foundC (.var 24)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hc : contC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false) (hj1 : j + 1 = n) :
    IOut k fsz S m0 cs ns pc pn O (iCut n fsz pcA rA wA) (dCut n fsz pcB rB wB) (PD S cs ns m0) j i kk st' :=
  .inr (.inr ⟨_, to_D hA hm hpc hok hcov (pd_done hA.p.1 hm.df (sameI hpre hfs hA hm hok)
    ((i_foundM hpre hfs hA hT hc hb).mp rfl) (by omega))⟩)

/-- **A miss after the bytes matched to the shorter length, then column `i + 1`.** -/
theorem i_miss (hok : edgeOk2 σLoop (iCut n fsz pcA rA wA) (oCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((iCut n fsz pcA rA wA).dirty ++ [(0, 0, fsz)]).all
      (covered σLoop [] (iCut n fsz pcA rA wA) (oCut n fsz pcB rB wB)) = true)
    (hL : loopC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = true)
    (hT : (foundC (.var 24)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hc : contC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false) :
    IOut k fsz S m0 cs ns pc pn (oCut n fsz pcB rB wB) I Nx PNx j i kk st' := by
  have hne : colAt cs i ≠ nameAt ns j := fun h => Bool.false_ne_true ((i_foundM hpre hfs hA hT hc hb).mpr h)
  obtain ⟨⟨-, hj, hi, h20, -⟩, -⟩ := hA.p
  have hlt := (loop_t hL h20 ((hA.fixed.regs .rcx).trans (rcx_len hpre)) (lens_lt hpre hi hj).2.2 hi).mp rfl
  exact .inr (.inl ⟨_, to_O hpre hfs hn hA hm hpc hok hcov
    (po_loop hA.p.1 hm.df (sameI hpre hfs hA hm hok) hne (by omega) (hA.fixed.regs .rdx))⟩)

omit hn hm hpc in
/-- **Past the last column after the bytes matched to the shorter length**: refuted. -/
theorem i_last (hL : loopC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hT : (foundC (.var 24)).eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hc : contC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false)
    (hb : byteC.eval ((iCut n fsz pcA rA wA).envAt k g st.data) = false) : False := by
  have hne : colAt cs i ≠ nameAt ns j := fun h => Bool.false_ne_true ((i_foundM hpre hfs hA hT hc hb).mpr h)
  obtain ⟨⟨-, hj, hi, h20, -⟩, -⟩ := hA.p
  have hlast := (loop_t hL h20 ((hA.fixed.regs .rcx).trans (rcx_len hpre)) (lens_lt hpre hi hj).2.2 hi).not.mp
    Bool.false_ne_true
  exact last_false hpre hA.p.1 hne (by omega)

end

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
