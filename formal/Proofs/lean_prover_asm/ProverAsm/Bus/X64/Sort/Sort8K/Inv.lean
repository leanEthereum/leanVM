module

public import ProverAsm.Bus.X64.Sort.Sort8K.Sem
public import ProverAsm.Bus.X64.Sort.Sort8K.Facts

/-!
# `sort8_stable`: the facts at its cuts

Over the 8 pairs `xs` at `v` (RDI at the entry), `dst` (RSI) and the scratch (RDX), the comparison `lt`.

- `sort4_stable` on a group `y 0` to `y 3` (`grp xs i0`, the group from element `i0`): the first two comparisons
  `k1`, `k2` pick `a`, `b`, `c`, `d` (`jA` to `jD`), the next two `k3`, `k4` the minimum, the maximum and the two
  unknowns (`jMin` to `jUR`), the fifth `k5` the unknowns' order; the four in order are `sort4M` (`run4_eq`).
- The cuts' facts: `PA i0`, `PB i0` the ghosts of `ca`, `cb` on the group from `i0`; `PA2`, `PB2` with the scratch's
  first four the first group's run; `PM j` at the merge after `j` steps from each end: the scratch the two runs, the
  four element pointers at the merge's state `stAt`, `dst`'s first and last `j` elements `sort8M`'s.
- The memory: the frame (`Fr`), `dst` and the scratch (`Wr`) are all a leaf writes (`cov`); the runtime's invariant
  (`inv_leaf`), the bytes a leaf misses (`keep_pair`), and the elements the code reads (`elAt_eq`) and writes
  (`copy_pair`).
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Model.Sort (sort4M sort4Sel)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## `sort4_stable`'s picks, on a group `y 0` to `y 3` -/

section
variable {α : Type} (lt : α → α → Bool) (y : Nat → α)

def k1 : Bool := lt (y 1) (y 0)
def k2 : Bool := lt (y 3) (y 2)
def jA : Nat := if k1 lt y then 1 else 0
def jB : Nat := if k1 lt y then 0 else 1
def jC : Nat := if k2 lt y then 3 else 2
def jD : Nat := if k2 lt y then 2 else 3
def k3 : Bool := lt (y (jC lt y)) (y (jA lt y))
def k4 : Bool := lt (y (jD lt y)) (y (jB lt y))
def jMin : Nat := if k3 lt y then jC lt y else jA lt y
def jMax : Nat := if k4 lt y then jB lt y else jD lt y
def jUL : Nat := if k3 lt y then jA lt y else if k4 lt y then jC lt y else jB lt y
def jUR : Nat := if k4 lt y then jD lt y else if k3 lt y then jB lt y else jC lt y
def k5 : Bool := lt (y (jUR lt y)) (y (jUL lt y))

/-- The four `sort4_stable` writes. -/
def run4 : List α :=
  [y (jMin lt y), y (if k5 lt y then jUR lt y else jUL lt y), y (if k5 lt y then jUL lt y else jUR lt y),
    y (jMax lt y)]

/-- **The four written are `sort4_stable`'s.** -/
theorem run4_eq : run4 lt y = sort4M lt (y 0) (y 1) (y 2) (y 3) := by
  unfold run4 k5 jMin jMax jUL jUR k3 k4 jA jB jC jD k1 k2
  simp only [sort4M, sort4Sel]
  split_ifs <;> rfl

theorem jA_eq : jA lt y = (k1 lt y).toNat := by unfold jA; cases k1 lt y <;> rfl
theorem jB_eq : jB lt y = (!k1 lt y).toNat := by unfold jB; cases k1 lt y <;> rfl
theorem jC_eq : jC lt y = 2 + (k2 lt y).toNat := by unfold jC; cases k2 lt y <;> rfl
theorem jD_eq : jD lt y = 3 - (k2 lt y).toNat := by unfold jD; cases k2 lt y <;> rfl

theorem picks_lt : jMin lt y < 4 ∧ jMax lt y < 4 ∧ jUL lt y < 4 ∧ jUR lt y < 4 := by
  unfold jMin jMax jUL jUR jA jB jC jD
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> decide

end

/-- The group of four from element `i0`. -/
def grp (xs : List (Nat × Nat)) (i0 : Nat) (j : Nat) : Nat × Nat := xs.getD (i0 + j) default

/-! ## The facts at the cuts -/

section
variable (lt : Nat × Nat → Nat × Nat → Bool) (rt : Runtime) (σ : RtState) (xs : List (Nat × Nat))
  (m0 : MachineData)

/-- The first group's run. -/
abbrev run0 : List (Nat × Nat) := run4 lt (grp xs 0)

/-- The second group's run. -/
abbrev run1 : List (Nat × Nat) := run4 lt (grp xs 4)

/-- The merge's comparisons. -/
abbrev cmpM : Nat → Nat → Bool := cmpOf lt (run0 lt xs) (run1 lt xs)

/-- `ca` on the group from `i0`: the offsets of `a`, `b`, `c - 32`, `d` in the group. -/
def PA (i0 : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PE rt σ g d ∧ g 18 = BitVec.ofNat 64 (16 * (k1 lt (grp xs i0)).toNat) ∧
    g 19 = BitVec.ofNat 64 (16 * (!k1 lt (grp xs i0)).toNat) ∧
    g 20 = BitVec.ofNat 64 (16 * (k2 lt (grp xs i0)).toNat) ∧
    g 21 = BitVec.ofNat 64 (16 * (3 - (k2 lt (grp xs i0)).toNat))

/-- `cb` on the group from `i0`: the offsets in `v` of the minimum, the maximum, `unknown_left`, `unknown_right`. -/
def PB (i0 : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PE rt σ g d ∧ g 22 = BitVec.ofNat 64 (16 * (i0 + jMin lt (grp xs i0))) ∧
    g 23 = BitVec.ofNat 64 (16 * (i0 + jMax lt (grp xs i0))) ∧
    g 24 = BitVec.ofNat 64 (16 * (i0 + jUL lt (grp xs i0))) ∧
    g 25 = BitVec.ofNat 64 (16 * (i0 + jUR lt (grp xs i0)))

/-- `ca` on the second group, the scratch's first four the first group's run. -/
def PA2 : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PA lt rt σ xs 4 g d ∧ ElemsAt PairAt 16 d.dmem (reg m0 .rdx) (run0 lt xs)

/-- `cb` on the second group, the scratch's first four the first group's run. -/
def PB2 : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PB lt rt σ xs 4 g d ∧ ElemsAt PairAt 16 d.dmem (reg m0 .rdx) (run0 lt xs)

/-- The merge after `j` steps from each end: the scratch the two runs; `left`, `right`, `left_rev`, `right_rev` at
the merge's state; `dst`'s first and last `j` elements `sort8M`'s. -/
def PM (j : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PE rt σ g d ∧ ElemsAt PairAt 16 d.dmem (reg m0 .rdx) (run0 lt xs ++ run1 lt xs) ∧
    g 26 = reg m0 .rdx + BitVec.ofNat 64 (16 * (stAt (cmpM lt xs) j).a) ∧
    g 27 = reg m0 .rdx + BitVec.ofNat 64 (16 * (4 + (stAt (cmpM lt xs) j).b)) ∧
    g 28 = reg m0 .rdx + BitVec.ofNat 64 (16 * ((stAt (cmpM lt xs) j).p - 1)) ∧
    g 29 = reg m0 .rdx + BitVec.ofNat 64 (16 * (3 + (stAt (cmpM lt xs) j).q)) ∧
    ∀ i < j, PairAt d.dmem (reg m0 .rsi + BitVec.ofNat 64 (16 * i)) ((sort8M lt xs).getD i default) ∧
      PairAt d.dmem (reg m0 .rsi + BitVec.ofNat 64 (16 * (7 - i))) ((sort8M lt xs).getD (7 - i) default)

end

/-! ## The layout -/

/-- The frame's 40 bytes below the return address. -/
def Fr (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - 40 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat

/-- The entry's areas, in numbers: the stack's bounds, `v`, `dst`, the scratch below `2^64`, apart from each other
and from the 48 bytes of the frame and the return address. -/
structure Lay (m0 : MachineData) : Prop where
  f : 40 ≤ (rspOf m0).toNat
  r8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  v : (reg m0 .rdi).toNat + 128 ≤ 2 ^ 64
  d : (reg m0 .rsi).toNat + 128 ≤ 2 ^ 64
  c : (reg m0 .rdx).toNat + 128 ≤ 2 ^ 64
  dc : Apart (reg m0 .rsi) 128 (reg m0 .rdx) 128
  dv : Apart (reg m0 .rsi) 128 (reg m0 .rdi) 128
  cv : Apart (reg m0 .rdx) 128 (reg m0 .rdi) 128
  fv : Apart (rspOf m0 - BitVec.ofNat 64 40) 48 (reg m0 .rdi) 128
  fd : Apart (rspOf m0 - BitVec.ofNat 64 40) 48 (reg m0 .rsi) 128
  fc : Apart (rspOf m0 - BitVec.ofNat 64 40) 48 (reg m0 .rdx) 128

theorem Lay.f40 {m0 : MachineData} (h : Lay m0) : (rspOf m0 - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - 40 :=
  rsp_sub h.f

theorem add_toNat {x : BitVec 64} {n i : Nat} (h : x.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i :=
  toNat_add_ofNat _ _ (by omega)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData} {k : Nat}

theorem lay_of (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S) : Lay m0 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hD, hC, hV, hDC, hDV, hCV⟩ := areas hpre
  exact ⟨by omega, hS1, hV.1, hD.1, hC.1, hDC, hDV, hCV, apart_frame hpre hS hV, apart_frame hpre hS hD,
    apart_frame hpre hS hC⟩

/-- The regions of a cut until the merge: the frame, `v`, `dst`, the scratch. -/
theorem regions_rs0 {c : Cut2} {g : Nat → BitVec 64} (hf : Fixed m0 40 g) (hrs : c.rs = rs0) (d : MachineData) :
    (c.envAt k g d).regions =
      [(rspOf m0 - BitVec.ofNat 64 40, 48), (reg m0 .rdi, 128), (reg m0 .rsi, 128), (reg m0 .rdx, 128)] := by
  show c.rs.map _ = _
  rw [hrs]
  simp only [rs0, List.map_cons, List.map_nil]
  rw [show g 17 = rspOf m0 - BitVec.ofNat 64 40 by rw [← hf.base]; simp,
    show g 5 = reg m0 .rdi from hf.regs .rdi, show g 4 = reg m0 .rsi from hf.regs .rsi,
    show g 3 = reg m0 .rdx from hf.regs .rdx]

/-- The regions of a merge cut: the frame, `dst`, the scratch, the four elements. -/
theorem regions_rsM {c : Cut2} {g : Nat → BitVec 64} (hf : Fixed m0 40 g) (hrs : c.rs = rsM) (d : MachineData) :
    (c.envAt k g d).regions =
      [(rspOf m0 - BitVec.ofNat 64 40, 48), (reg m0 .rsi, 128), (reg m0 .rdx, 128), (g 26, 16), (g 27, 16),
        (g 28, 16), (g 29, 16)] := by
  show c.rs.map _ = _
  rw [hrs]
  simp only [rsM, List.map_cons, List.map_nil]
  rw [show g 17 = rspOf m0 - BitVec.ofNat 64 40 by rw [← hf.base]; simp,
    show g 4 = reg m0 .rsi from hf.regs .rsi, show g 3 = reg m0 .rdx from hf.regs .rdx]

end

theorem scr_not_fr {m0 : MachineData} (hl : Lay m0) {i : Nat} (hi : i < 128) : ¬Fr m0 (reg m0 .rdx + BitVec.ofNat 64 i) := by
  have := hl.fc
  have := hl.f40
  have := hl.c
  unfold Apart at *
  rintro ⟨h1, h2⟩
  rw [add_toNat hl.c hi] at h1 h2
  omega

/-! ## What a leaf writes -/

/-- The ranges a leaf may write: the frame's 40 bytes (region 0), `dst` (region `iD`), the scratch (`iC`). -/
def LimOk (iD iC : Nat) (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 40) ∨ ((q.1 = iD ∨ q.1 = iC) ∧ q.2.2 ≤ 128)

instance (iD iC : Nat) (lim : List (Nat × Nat × Nat)) : Decidable (LimOk iD iC lim) := by
  unfold LimOk; infer_instance

section
variable {m0 : MachineData} {E : Env} {g : Nat → BitVec 64}

/-- **A byte a leaf may write**: the frame's, `dst`'s or the scratch's. -/
theorem cov {iD iC : Nat} {lim : List (Nat × Nat × Nat)} (hl : Lay m0) (hlim : LimOk iD iC lim)
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (hD : E.regions[iD]? = some (reg m0 .rsi, 128)) (hC : E.regions[iC]? = some (reg m0 .rdx, 128))
    {a : BitVec 64} (h : InLim E lim a) : Fr m0 a ∨ Wr m0 g a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have f40 := hl.f40
  have := hl.f
  rcases hlim q hq with ⟨e, hh⟩ | ⟨e | e, hh⟩ <;> rw [e] at hb
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact .inl ⟨by omega, by omega⟩
  · rw [hD] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact .inr (.inl ((inRange_iff hl.d).mpr ⟨by omega, by omega⟩))
  · rw [hC] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    exact .inr (.inr ((inRange_iff hl.c).mpr ⟨by omega, by omega⟩))

/-- A frame byte is in a cut's dirty frame range. -/
theorem fr_dirty {B : Env} (hl : Lay m0) (h0 : B.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    {a : BitVec 64} (h : Fr m0 a) : InLim B [(0, 0, 40)] a := by
  have f40 := hl.f40
  have := hl.f
  obtain ⟨h1, h2⟩ := h
  exact ⟨_, List.mem_singleton_self _, _, _, h0, by simp only; omega, by simp only; omega⟩

/-- A byte of the frame's range is the frame's. -/
theorem fr_of (hl : Lay m0) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) {a : BitVec 64}
    (h : InLim E [(0, 0, 40)] a) : Fr m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [h0] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
  have f40 := hl.f40
  have := hl.f
  exact ⟨by simp only at h1; omega, by simp only at h2; omega⟩

/-- A byte apart from every range of `lim` is not written. -/
theorem not_inLim {lim : List (Nat × Nat × Nat)} {y : BitVec 64}
    (h : ∀ q ∈ lim, ∀ b sz, E.regions[q.1]? = some (b, sz) → y.toNat < b.toNat + q.2.1 ∨ b.toNat + q.2.2 ≤ y.toNat) :
    ¬InLim E lim y := fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
  rcases h q hq b sz hb with h3 | h3 <;> omega

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}

/-- A byte the leaf may write is not the runtime's. -/
theorem not_own (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S) {g : Nat → BitVec 64} {a : BitVec 64}
    (h : Fr m0 a ∨ Wr m0 g a) : ¬σ.own a := by
  have hl := lay_of hpre hS
  obtain ⟨-, -, -, -, -, ⟨hoff, -⟩, -⟩ := id hpre
  rcases h with ⟨h1, h2⟩ | h | h
  · exact (frame_ok hpre hS h1 (by omega)).2.2
  · rw [inRange_iff hl.d] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact (hoff (reg m0 .rsi, 8 * 16) (by simp)).2.1 i hi
  · rw [inRange_iff hl.c] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact (hoff (reg m0 .rdx, 8 * 16) (by simp)).2.1 i hi

/-- **The runtime's invariant across a leaf** whose writes lie in the frame, `dst` and the scratch. -/
theorem inv_leaf (hpre : Sort8Pre rt S σ PairAt 16 xs m0) (hS : 40 ≤ S) {E : Env} {Sy : SState}
    {d d' : MachineData} (hE : E.mem0 = d.dmem) (hwf : E.WFRo) (hm : Match E Sy d') {iD iC : Nat}
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hlim : LimOk iD iC lim)
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48))
    (hD : E.regions[iD]? = some (reg m0 .rsi, 128)) (hC : E.regions[iC]? = some (reg m0 .rdx, 128))
    (hinv : rt.Inv σ d.dmem) : rt.Inv σ d'.dmem :=
  rt.inv_frame σ _ _ hinv fun p hp => by
    rw [← hE]
    exact hm.sameOutside_within hwf hw p fun h =>
      not_own (g := fun _ => 0) hpre hS (cov (lay_of hpre hS) hlim h0 hD hC h) hp

end

/-! ## The elements read and written -/

section
variable {E : Env}

/-- **An element read** at byte `o` of region `r`. -/
theorem elAt_eq {r o : Nat} {b : BitVec 64} {n : Nat} (hb : E.regions[r]? = some (b, n)) {x : Nat × Nat}
    (h : PairAt E.mem0 (b + BitVec.ofNat 64 o) x) : elAt E r o = x := by
  have h2 := h.2
  simp only [off, addr_add] at h2
  unfold elAt
  rw [Coarsen.load_usize hb h.1, Coarsen.load_usize hb h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.1.1, Nat.mod_eq_of_lt h.2.1]

theorem getD_pair {L : List (Nat × Nat)} {i : Nat} (h : i < L.length) : L[i] = L.getD i default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- An element of a slice. -/
theorem pair_of {d : DataMem} {b : BitVec 64} {L : List (Nat × Nat)} (h : ElemsAt PairAt 16 d b L) {i : Nat}
    (hi : i < L.length) : PairAt d (b + BitVec.ofNat 64 (16 * i)) (L.getD i default) := by
  rw [← getD_pair hi]; exact h i hi

/-- **An element written**: a copy of the element `x` at `src`, at byte `o` of region `r`. -/
theorem copy_pair [Kraken.Labels] {Sy : SState} {d' : MachineData} (hm : Match E Sy d') {r o : Nat} {src : Env → Nat × Nat}
    (hc : CopyW Sy r o src) {b : BitVec 64} {n : Nat} (hb : E.regions[r]? = some (b, n)) (hon : o + 16 ≤ n)
    {x : Nat × Nat} (hx : elAt E (src E).1 (src E).2 = x) : PairAt d'.dmem (b + BitVec.ofNat 64 o) x := by
  obtain ⟨v0, hw0, he0⟩ := hc 0 (by decide)
  obtain ⟨v1, hw1, he1⟩ := hc 1 (by decide)
  have u0 := Coarsen.usize_leaf (off := o) hm hb (by omega) (by simpa using hw0)
  have u1 := Coarsen.usize_leaf (off := o + 8) hm hb (by omega) (by simpa using hw1)
  rw [he0 E] at u0
  rw [he1 E] at u1
  unfold elAt at hx
  rw [← hx]
  refine ⟨by simpa using u0, ?_⟩
  simp only [off, addr_add]
  simpa using u1

/-- **A slice a leaf misses** stays. -/
theorem elems_keep [Kraken.Labels] {Sy : SState} {d d' : MachineData} (hE : E.mem0 = d.dmem) (hwf : E.WFRo)
    (hm : Match E Sy d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) {b : BitVec 64}
    {L : List (Nat × Nat)} (h : ElemsAt PairAt 16 d.dmem b L)
    (hfar : ∀ i < 16 * L.length, ¬InLim E lim (b + BitVec.ofNat 64 i)) : ElemsAt PairAt 16 d'.dmem b L :=
  ElemsAt.of_eq pairAt_local h fun i hi => by
    rw [← hE]; exact hm.sameOutside_within hwf hw _ (hfar i hi)

/-- **A byte a leaf does not write**: byte `[lo, hi)` of region `iT` (128 bytes at `bT`), where `lim` writes only the
frame's 40 bytes, region `iO` (128 bytes at `bO`) and bytes of `iT` outside `[lo, hi)`. -/
theorem far_in {m0 : MachineData} (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) {iT iO : Nat}
    {bT bO : BitVec 64} (hT : E.regions[iT]? = some (bT, 128)) (hO : E.regions[iO]? = some (bO, 128))
    (hTn : bT.toNat + 128 ≤ 2 ^ 64) (hFT : Apart (rspOf m0 - BitVec.ofNat 64 40) 48 bT 128)
    (hTO : Apart bT 128 bO 128) {lo hi : Nat} (hhi : hi ≤ 128) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 40) ∨ (q.1 = iO ∧ q.2.2 ≤ 128) ∨ (q.1 = iT ∧ (hi ≤ q.2.1 ∨ q.2.2 ≤ lo))) :
    ∀ i, lo ≤ i → i < hi → ¬InLim E lim (bT + BitVec.ofNat 64 i) := by
  rintro i h1 h2 ⟨q, hq, b, sz, hb, ha1, ha2⟩
  rw [toNat_add_ofNat _ _ (by omega)] at ha1 ha2
  unfold Apart at hFT hTO
  rcases hlim q hq with ⟨e, hq2⟩ | ⟨e, hq2⟩ | ⟨e, hq2⟩ <;> rw [e] at hb
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    omega
  · rw [hO] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    omega
  · rw [hT] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    omega

/-- **A pair a leaf misses** stays. -/
theorem keep_pair [Kraken.Labels] {Sy : SState} {d d' : MachineData} (hE : E.mem0 = d.dmem) (hwf : E.WFRo) (hm : Match E Sy d')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) {a : BitVec 64} {x : Nat × Nat}
    (h : PairAt d.dmem a x) (hfar : ∀ i < 16, ¬InLim E lim (a + BitVec.ofNat 64 i)) : PairAt d'.dmem a x :=
  pairAt_local _ _ _ _ h fun i hi => by
    rw [← hE]; exact hm.sameOutside_within hwf hw _ (hfar i hi)

end

end

end ProverAsm.Bus.X64.Sort.Sort8K
