module

public import X86.Pilot.CovDefs
public import X86.Pilot.CovExitWalks
public import X86.Pilot.CovModel

/-!
# `coverage::sorted_firsts`: the postcondition and the exit

`Post`: `out` holds `Vec { cap: n, ptr, len }` with `len = |sorted_firsts(claims)|`, `ptr` dangling (8) at `n = 0`,
else a block born in the call, live with `8 n` bytes, whose first `len` words are the result; the caller's registry
entries kept; every byte outside `out`, the block, the registry, the callees' window and the frame as it was.

`exit238`: from the exit's cut, the walk writes R13, R12, RAX to `out` and returns.
-/

namespace X86.Pilot.Cov

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [AllocModel]

/-- Claim `i`'s 64 bytes at the entry. -/
def keyOf (m : MachineData) (i : Nat) : List UInt8 :=
  (List.range 64).map fun r => (m.dmem.get? (clOf m + BitVec.ofNat 64 (64 * i + r))).getD 0

/-- `sorted_firsts(claims)`. -/
def firsts (m : MachineData) : List Nat := CovModel.sortedFirsts (keyOf m) (nOf m)

/-- The result's pointer. -/
def ptrOf (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The postcondition. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (nOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (firsts m).length ∧
    (nOf m = 0 → ptrOf m m' = BitVec.ofNat 64 8) ∧
    (nOf m ≠ 0 → HeapBlk m (ptrOf m m') (nOf m * 8) m' ∧
      ∀ t < (firsts m).length, word m'.dmem (ptrOf m m' + BitVec.ofNat 64 (8 * t)) =
        BitVec.ofNat 64 ((firsts m).getD t 0)) ∧
    Keep m m' ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ (nOf m ≠ 0 ∧ InRange (ptrOf m m') (nOf m * 8) q) ∨
      InRange base size q ∨ InRange (winBase m 176 120) (stack + 120) q ∨
      InRange (rspOf m - BitVec.ofNat 64 176) 176 q) ∧
    Saved m m'

end

/-- **A word a leaf wrote** at offset `o` of a region. -/
theorem leaf_wordAt [Labels] {S : SState} {env : Env} {d : MachineData} (hm : Match env S d) (hwf : env.WF) {r : Nat}
    {b : BitVec 64} {sz o : Nat} (hb : env.regions[r]? = some (b, sz)) (h8 : o + 8 ≤ sz) :
    word d.dmem (b + BitVec.ofNat 64 o) = (loadSym S.mem r o 8).eval env := by
  have h := (hm.loadSym hwf hb (o := o) (n := 8) h8 (by decide)).1
  unfold word
  rw [h]
  simp

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData}

/-- **The exit**: `out` gets ghosts 19, 18, 20; the return, `Saved`; the walk writes only `out`. -/
theorem exit238 (hp : Placed code k) {hs : List (Sym × Sym)} {ho : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m0 176 (allocO m0 176 120) (CovExit.c238 hs ho) P g st) :
    Eventually stepX (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Saved m0 st'.data ∧
      word st'.data.dmem (g Reg64.rdi.idx) = g 19 ∧ word st'.data.dmem (g Reg64.rdi.idx + BitVec.ofNat 64 8) = g 18 ∧
      word st'.data.dmem (g Reg64.rdi.idx + BitVec.ofNat 64 16) = g 20 ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧
      SameOutside st.data.dmem st'.data.dmem (fun a => InRange (g Reg64.rdi.idx) 24 a) ∧
      SameOutside m0.dmem st'.data.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 176) 176 a ∨
        InRange (g Reg64.rdi.idx) 24 a ∨ InOuter (allocO m0 176 120) a ∨
        InOuter ((CovExit.c238 hs ho).H k g st.data) a)) st := by
  let E := (CovExit.c238 hs ho).envAt k g st.data
  have hb0 : E.regions[0]? = some (g 17, 184) := rfl
  have hb1 : E.regions[1]? = some (g 21, 24) := rfl
  have h21 : g 21 = g Reg64.rdi.idx := by
    have := hA.m.aliases (.var Reg64.rdi.idx) 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 176 := hA.fixed.base_eq
  have hn0 := hA.wf.noWrap 0 _ _ hb0
  have hn1 := hA.wf.noWrap 1 _ _ hb1
  unfold NoWrap at hn0 hn1
  refine hA.walk hp CovExit.w238 (by walk_ret) ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc2, hsp2, hsv, hso⟩ := hA.exit hm hpc CovExit.okX
  have hw0 := leaf_wordAt hm hA.wf hb1 (o := 0) (by decide)
  have hw8 := leaf_wordAt hm hA.wf hb1 (o := 8) (by decide)
  have hw16 := leaf_wordAt hm hA.wf hb1 (o := 16) (by decide)
  rw [BitVec.add_zero, CovExit.ldX0] at hw0
  rw [CovExit.ldX8] at hw8
  rw [CovExit.ldX16] at hw16
  rw [h21] at hw0 hw8 hw16
  refine ⟨hpc2, hsp2, hsv, hw0, hw8, hw16, hA.live_leaf (reg_memO m0 176 120) hm CovExit.limX CovExit.fitX,
    (hm.sameOutside_within hA.wf CovExit.limX).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_,
    hso.mono fun a h => ?_⟩
  · rw [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [← h21, inRange_iff (by omega)]
    exact ⟨h1, h2⟩
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h
    · simp only [CovExit.c238, CovExit.c238b, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl
      · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inl ?_
        rw [← h17, inRange_iff (by omega)]
        exact ⟨h1, h2⟩
      · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine .inr (.inl ?_)
        rw [← h21, inRange_iff (by omega)]
        exact ⟨h1, h2⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

end

end

end X86.Pilot.Cov
