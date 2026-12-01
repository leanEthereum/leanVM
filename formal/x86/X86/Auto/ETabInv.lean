module

public import X86.Auto.ETabWalks
public import X86.Auto.ETabDefs
public import X86.Auto.ETWDefs
public import X86.Auto.ETSDefs
public import X86.Auto.ETabRules
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`: the invariants and the contract's facts

The window below the frame is `EqTab.Z D n` bytes from the return address (`cw`: the callees' part); the cuts carry
the blocks the callees made (`Blk`: fresh at the entry, live), the headers they wrote (`low`'s at frame offset 8,
`high`'s at 32, the output's), their tables, and the registry as at the entry but for those blocks (`Rg`). What a
leaf keeps from the entry comes from `DispEntry` (`dispEntry_of`): every byte but the output's header, the window, the
registry and bytes that were not data memory.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The callees' part of the window. -/
def cw (D : Nat) (m : MachineData) : Nat := 112 * (nOf m / 10) + D + 80

/-- The outer ranges: the window, the registry. -/
abbrev Ow (D : Nat) (m : MachineData) : List (BitVec 64 × Nat) := allocO m 96 (cw D m)

omit [XHostV] in
theorem z_eq (D : Nat) (m : MachineData) : stack + cw D m + 96 = Z D (nOf m) := by unfold cw Z; omega

omit [XHostV] in
theorem winB (D : Nat) (m : MachineData) : winBase m 96 (cw D m) = K D m := by
  unfold winBase K
  rw [z_eq]

/-- The window and the frame. -/
theorem win {D : Nat} {m : MachineData} (hpre : Pre D m) : AllocWin m 96 (cw D m) := by
  have h := hpre.old
  refine ⟨by rw [z_eq]; exact h.sp, ?_, by rw [winB, z_eq]; exact h.wNw, by rw [winB, z_eq]; exact h.wG, h.df⟩
  rw [winB]
  exact fun i hi => h.wMap i (by rw [← z_eq]; omega)

/-- The frame's base, the callees' return slot. -/
abbrev Fb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 96

/-- `high`'s length and `r[10..]`. -/
def hn (m : MachineData) : Nat := 2 ^ (nOf m - 10)
def rH (m : MachineData) (k : Nat) : El := rV m (k + 10)

/-- A block a callee made: nonnull, 16-byte aligned, fresh at the entry, live, with no entry at the entry. -/
structure Blk (m : MachineData) (d : DataMem) (x : BitVec 64) (n : Nat) : Prop where
  ne : x ≠ 0
  al : x.toNat % 16 = 0
  fr : Fresh m.dmem d x n
  lv : live d x = some n
  was : live m.dmem x = none

/-- The registry as at the entry, but for the blocks `xs`. -/
def Rg (m : MachineData) (d : DataMem) (xs : List (BitVec 64)) : Prop := ∀ p, p ∉ xs → live d p = live m.dmem p

/-- A `Vec<F128>` header at `v`: capacity and length `l`, pointer `p`. -/
def Hd (d : DataMem) (v p : BitVec 64) (l : Nat) : Prop :=
  word d v = BitVec.ofNat 64 l ∧ word d (v + BitVec.ofNat 64 8) = p ∧
    word d (v + BitVec.ofNat 64 16) = BitVec.ofNat 64 l

/-- `low = eq_table_serial(r[..10])` at frame offset 8. -/
structure Low (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop where
  b : Blk m d q 16384
  hd : Hd d (Fb m + BitVec.ofNat 64 8) q 1024
  t : TblAt d q (eqT (rV m) 10) 1024

/-- `high = eq_table(r[10..])` at frame offset 32. -/
structure High (m : MachineData) (d : DataMem) (x : BitVec 64) : Prop where
  b : Blk m d x (16 * hn m)
  hd : Hd d (Fb m + BitVec.ofNat 64 32) x (hn m)
  t : TblAt d x (eqTab (rH m) (nOf m - 10)) (hn m)

/-- The result in the caller's header. -/
structure Out (m : MachineData) (d : DataMem) (o : BitVec 64) : Prop where
  b : Blk m d o (szOf m)
  hd : Hd d (EqTableSerial.outOf m) o (lenOf m)
  t : TblAt d o (eqTab (rV m) (nOf m)) (lenOf m)

/-- **A range as at the entry** at a leaf (`leafSame`): data memory at the entry, apart from the output's header, the
window and the registry. -/
theorem agreeE {D : Nat} {m d : MachineData} (hpre : Pre D m)
    (hs : SameOutside m.dmem d.dmem fun a => InRange (outOf m) 24 a ∨
      InRange (winBase m 96 (cw D m)) (stack + cw D m + 96 + 8) a ∨ InRange base size a ∨ m.dmem.get? a = none)
    {x : BitVec 64} {n : Nat} (hmap : Mapped m.dmem x n) (hnw : NoWrap x n)
    (hO : Apart x n (EqTableSerial.outOf m) 24) (hW : Apart x n (K D m) (Z D (nOf m) + 8)) (hG : Apart x n base size)
    {a : BitVec 64} (ha : InRange x n a) : d.dmem.get? a = m.dmem.get? a := by
  refine hs a fun h => ?_
  have hb := base_nw (self := ‹AllocModel›)
  have hw := hpre.old.wNw
  have ho := hpre.old.oNw
  rw [winB, z_eq] at h
  rcases h with h | h | h | h
  · exact not_in_apart hnw ho hO ha h
  · exact not_in_apart hnw hw hW ha h
  · exact not_in_apart hnw hb hG ha h
  · have := mapped_at hmap hnw ha
    rw [h] at this
    cases this

/-- A word as at the entry. -/
theorem agreeW {D : Nat} {m d : MachineData} (hpre : Pre D m)
    (hs : SameOutside m.dmem d.dmem fun a => InRange (outOf m) 24 a ∨
      InRange (winBase m 96 (cw D m)) (stack + cw D m + 96 + 8) a ∨ InRange base size a ∨ m.dmem.get? a = none)
    {x : BitVec 64} {n : Nat} (hmap : Mapped m.dmem x n) (hnw : NoWrap x n)
    (hO : Apart x n (EqTableSerial.outOf m) 24) (hW : Apart x n (K D m) (Z D (nOf m) + 8)) (hG : Apart x n base size)
    {o : Nat} (ho : o + 8 ≤ n) : word d.dmem (x + BitVec.ofNat 64 o) = word m.dmem (x + BitVec.ofNat 64 o) := by
  refine word_congr fun i hi => agreeE hpre hs hmap hnw hO hW hG ?_
  unfold NoWrap at hnw
  rw [inRange_iff hnw, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- `r`'s elements below `j` as at the entry. -/
theorem agreeR {D : Nat} {m d : MachineData} (hpre : Pre D m)
    (hs : SameOutside m.dmem d.dmem fun a => InRange (outOf m) 24 a ∨
      InRange (winBase m 96 (cw D m)) (stack + cw D m + 96 + 8) a ∨ InRange base size a ∨ m.dmem.get? a = none)
    (hr : rP d = rP m) {i : Nat} (hi : i < nOf m) : rV d i = rV m i := by
  have h := hpre.old
  unfold EqTableSerial.rV
  rw [hr, agreeW hpre hs h.rMap h.rNw h.rO h.rW h.rG (o := 16 * i) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    agreeW hpre hs h.rMap h.rNw h.rO h.rW h.rG (o := 16 * i + 8) (by omega)]

omit [XHostV] [AllocModel] in
/-- A data-memory range and a range of bytes that are not data memory, both nonempty: apart. -/
theorem apartNone {d : DataMem} {x y : BitVec 64} {n l : Nat} (hx : Mapped d x n)
    (hy : ∀ i < l, d.get? (y + BitVec.ofNat 64 i) = none) (hn : 0 < n) (hl : 0 < l) : Apart x n y l := by
  rcases sep_fresh hx hy with h | h | h
  · omega
  · omega
  · exact h

omit [AllocModel] in
/-- The leaf's state: memory as at the cut when the walk writes nothing. -/
theorem leafEq {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S d) (h0 : limOf S = []) :
    ∀ a, d.dmem.get? a = st.data.dmem.get? a := fun a =>
  hm.sameOutside_within hA.wf (writesWithin_limOf S) a fun ⟨q, hq, _⟩ => by rw [h0] at hq; cases hq

omit [AllocModel] in
/-- The leaf's state of a walk that writes only the callee's return slot: memory as at the cut but there. -/
theorem leafKeep {k : Nat} {m : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hA : At2H k m 96 O A P g st) (hr : A.rs[0]? = some (17, 104))
    (hm : Match (A.envAt k g st.data) S d) (h0 : limOf S = [(0, 0, 8)]) :
    SameOutside st.data.dmem d.dmem (InRange (Fb m) 8) := fun a ha =>
  hm.sameOutside_within hA.wf (writesWithin_limOf S) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha (by
    rw [h0, List.mem_singleton] at hq
    subst hq
    have hb' : (A.regions g)[0]? = some (b, sz) := hb
    rw [Cut.regions_get, hr] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hn := hA.wf.noWrap 0 (g 17) 104 hb
    unfold NoWrap at hn
    show InRange (rspOf m - BitVec.ofNat 64 96) 8 a
    rw [← Fixed.frame hA.fixed, inRange_iff (by omega)]
    exact ⟨by simpa using h1, by simpa using h2⟩)

omit [AllocModel] in
/-- A frame pointer at a cut whose region 0 is the frame. -/
theorem ev_frA {k : Nat} {m : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 96 O A P g st) (hr : A.rs[0]? = some (17, 104)) (o : Nat) :
    (Sym.ptr 0 (o : Nat)).eval (A.envAt k g st.data) = Fb m + BitVec.ofNat 64 o := by
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, 104) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr]
    rfl
  rw [eval_ptr hb o, Fixed.frame hA.fixed]

/-- The window's bytes, the statics' apart from the entry's other ranges. -/
abbrev WinE (D : Nat) (m : MachineData) (a : BitVec 64) : Prop := InRange (outOf m) 24 a ∨
  InRange (winBase m 96 (cw D m)) (stack + cw D m + 96 + 8) a ∨ InRange base size a ∨ m.dmem.get? a = none

open X86.End (numThreadsAddr inTaskAddr stackWin) in
/-- **`Amb` at a callee's entry** `d`: its window inside ours, the statics as at the entry, every block live at `d`
live at the entry or fresh. -/
theorem ambAt {D : Nat} {m d : MachineData} (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m)
    (hs : SameOutside m.dmem d.dmem (WinE D m)) (hfs : d.regs.fsBase = m.regs.fsBase)
    (hlv : ∀ q n, live d.dmem q = some n → live m.dmem q = some n ∨ ∀ p, InRange q n p → m.dmem.get? p = none)
    {K' : Nat} (hlo : (K D m).toNat ≤ (stackWin K' d).toNat)
    (hhi : (stackWin K' d).toNat + (K' + 8) ≤ (K D m).toNat + (Z D (nOf m) + 8)) : Amb K' d := by
  have hw := hpre.old.wNw
  have hb := base_nw (self := ‹AllocModel›)
  have ho := hpre.old.oNw
  refine ha.sub hfs (fun i hi => hs _ fun h => ?_) (hs _ fun h => ?_) hlv hw hlo hhi
  · have hin : InRange numThreadsAddr 8 (numThreadsAddr + BitVec.ofNat 64 i) := DispatchKit.inRange_self ha.numNw hi
    unfold WinE at h
    rw [winB, z_eq] at h
    rcases h with h | h | h | h
    · exact not_in_apart ha.numNw ho hpre.no hin h
    · exact not_in_apart ha.numNw hw ha.numWin hin h
    · exact not_in_apart ha.numNw hb ha.numReg hin h
    · have := ha.num i hi
      rw [h] at this
      cases this
  · unfold WinE at h
    rw [winB, z_eq] at h
    rcases h with h | h | h | h
    · exact hpre.io h
    · exact ha.inTaskWin h
    · exact ha.inTaskReg h
    · rw [ha.inTask] at h
      cases h

/-- A byte of the window (and the frame, the return address) is data memory at the entry. -/
theorem winByte {D : Nat} {m : MachineData} (hpre : Pre D m) {a : BitVec 64} (h1 : (K D m).toNat ≤ a.toNat)
    (h2 : a.toNat < (K D m).toNat + (Z D (nOf m) + 8)) : (m.dmem.get? a).isSome := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact hpre.old.wMap i hi

/-- Every byte allocated since the entry, but the registry's, is in the outer ranges `J`. -/
def JAll (m : MachineData) (J : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∀ a, m.dmem.get? a = none → (d.get? a).isSome → ¬ InRange base size a → InOuter J a

omit [XHostV] in
/-- `JAll` through a call (`At2H.callOAt`'s new outer ranges) from a leaf whose bytes that were not data memory at
the entry are the cut's. -/
theorem jallCall {m : MachineData} {J J' : List (BitVec 64 × Nat)} {d d1 d2 : DataMem} (hJ : JAll m J d)
    (h1 : ∀ a, m.dmem.get? a = none → d1.get? a = d.get? a)
    (hJJ : ∀ a, InOuter J a ∨ d1.get? a = none → InOuter J' a) : JAll m J' d2 := fun a h0 _ hb => by
  cases hd : d1.get? a with
  | none => exact hJJ a (.inr hd)
  | some v => exact hJJ a (.inl (hJ a h0 (by rw [← h1 a h0, hd]; rfl) hb))

/-- A leaf's bytes that were not data memory at the entry are the cut's (its writes in the frame or the output's
header, decided). -/
theorem leafNone {D k : Nat} {m : MachineData} {J : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d : MachineData} (hpre : Pre D m) (hA : At2H k m 96 (Ow D m ++ J) A P g st)
    (hr0 : A.rs[0]? = some (17, 96 + 8)) (hr1 : A.rs[1]? = some (5, 24))
    (hlim : (limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hm : Match (A.envAt k g st.data) S d) : ∀ a, m.dmem.get? a = none → d.dmem.get? a = st.data.dmem.get? a :=
  fun a h0 => hm.sameOutside_within hA.wf (writesWithin_limOf S) a fun hx => by
    rcases inLim_mc hA (win hpre) hr0 hr1 hlim hx with h | h
    · rw [winB, z_eq] at h
      have := winByte hpre ((inRange_iff hpre.old.wNw).mp h).1 ((inRange_iff hpre.old.wNw).mp h).2
      rw [h0] at this
      cases this
    · have := mapped_at hpre.old.oMap hpre.old.oNw h
      rw [h0] at this
      cases this

/-- The named values: `n`, `r`, more than 15 variables. -/
def Nm (m : MachineData) (g : Nat → BitVec 64) : Prop := g 18 = reg m .rdx ∧ g 19 = reg m .rsi ∧ 15 < nOf m

/-- Back from `eq_table_serial`. -/
def InvA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q, Low m d.dmem q ∧ Rg m d.dmem [q]

/-- Back from the recursive call. -/
def InvB (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q h, Low m d.dmem q ∧ High m d.dmem h ∧ Apart q 16384 h (16 * hn m) ∧ Rg m d.dmem [q, h]

/-- Back from `map_collect`. -/
def InvC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q h o, Low m d.dmem q ∧ High m d.dmem h ∧ Out m d.dmem o ∧ Apart q 16384 h (16 * hn m) ∧
    Apart o (szOf m) q 16384 ∧ Apart o (szOf m) h (16 * hn m) ∧ Rg m d.dmem [q, h, o]

/-- `high` dropped. -/
def InvS (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ q o, Low m d.dmem q ∧ Out m d.dmem o ∧ Apart o (szOf m) q 16384 ∧ Rg m d.dmem [q, o]

/-- `low` dropped. -/
def InvF (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Nm m g ∧ ∃ o, Out m d.dmem o ∧ Rg m d.dmem [o]

end

end

end X86.Auto.ETab
