module

public import X86.Pilot.CovTwo

/-!
# `coverage::sorted_firsts` at `n >= 2`: the exit

`exitD`: from `CovDedup.c238`, the walk writes R13, R12, RAX to `out` and returns (as `Cov.exit238`). `twoExit`:
`Post` from `P238`, the claims' bytes outside `Post`'s frame kept by `ClKept`.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

theorem dedupFrom_len (eq : Nat → Nat → Bool) : ∀ (last : Nat) (l : List Nat),
    (CovModel.dedupFrom eq last l).length ≤ l.length
  | _, [] => Nat.le_refl _
  | last, b :: t => by
    unfold CovModel.dedupFrom
    split
    · exact Nat.le_trans (dedupFrom_len eq last t) (Nat.le_succ _)
    · exact Nat.succ_le_succ (dedupFrom_len eq b t)

theorem dedup_len (eq : Nat → Nat → Bool) : ∀ l : List Nat, (CovModel.dedup eq l).length ≤ l.length
  | [] => Nat.le_refl _
  | a :: t => Nat.succ_le_succ (dedupFrom_len eq a t)

/-- The result is no longer than `n`. -/
theorem firsts_le (m0 : MachineData) : (firsts m0).length ≤ nOf m0 := by
  show (CovModel.dedup _ (CovModel.orderByKey _ (nOf m0))).length ≤ _
  exact Nat.le_trans (dedup_len _ _) (Nat.le_of_eq (CovModel.orderByKey_length _ _))

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData}

/-- **The exit of `n >= 2`**: `out` gets ghosts 19, 18, 20; the return, `Saved`; the walk writes only `out`. -/
theorem exitD (hp : Placed code k) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m0 176 (allocO m0 176 120) CovDedup.c238 P g st) :
    Eventually stepX (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Saved m0 st'.data ∧
      word st'.data.dmem (g Reg64.rdi.idx) = g 19 ∧ word st'.data.dmem (g Reg64.rdi.idx + BitVec.ofNat 64 8) = g 18 ∧
      word st'.data.dmem (g Reg64.rdi.idx + BitVec.ofNat 64 16) = g 20 ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧
      SameOutside st.data.dmem st'.data.dmem (fun a => InRange (g Reg64.rdi.idx) 24 a) ∧
      SameOutside m0.dmem st'.data.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 176) 176 a ∨
        InRange (g Reg64.rdi.idx) 24 a ∨ InOuter (allocO m0 176 120) a ∨
        InOuter (CovDedup.c238.H k g st.data) a)) st := by
  let E := CovDedup.c238.envAt k g st.data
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
  refine hA.walk hp CovDedup.w238 (by walk_ret) ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc2, hsp2, hsv, hso⟩ := hA.exit hm hpc CovDedup.okX
  have hw0 := leaf_wordAt hm hA.wf hb1 (o := 0) (by decide)
  have hw8 := leaf_wordAt hm hA.wf hb1 (o := 8) (by decide)
  have hw16 := leaf_wordAt hm hA.wf hb1 (o := 16) (by decide)
  rw [BitVec.add_zero, CovDedup.ldX0] at hw0
  rw [CovDedup.ldX8] at hw8
  rw [CovDedup.ldX16] at hw16
  rw [h21] at hw0 hw8 hw16
  refine ⟨hpc2, hsp2, hsv, hw0, hw8, hw16, hA.live_leaf (reg_memO m0 176 120) hm CovDedup.limX CovDedup.fitX,
    (hm.sameOutside_within hA.wf CovDedup.limX).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_,
    hso.mono fun a h => ?_⟩
  · rw [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [← h21, inRange_iff (by omega)]
    exact ⟨h1, h2⟩
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h
    · simp only [CovDedup.c238, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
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

/-- **The exit at `n >= 2`**: `Post`. -/
theorem twoExit (hp : Placed code k) (hpre : Pre m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) CovDedup.c238 (P238 m0) g st) :
    Eventually stepX (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Post m0 st'.data) st := by
  obtain ⟨⟨hkp, hb18, hcl, hn2, h19⟩, h20, hwd⟩ := hA.p
  have hrdi : g Reg64.rdi.idx = outOf m0 := hA.fixed.regs .rdi
  have hlt := hpre.nLt
  have hH := H_D (k := k) (d := st.data) (c := CovDedup.c238) rfl hA.fixed hlt
  have hnw18 : NoWrap (g 18) (nOf m0 * 8) := hA.hnw (g 18, nOf m0 * 8) (by rw [hH]; exact List.mem_cons_self)
  have hsep := sep_fresh hpre.oMap hb18.born
  have hnwo := hpre.oNw
  have hnwc := hpre.cNw
  have oc := hpre.oc
  have hL := firsts_le m0
  have h20l := (g 20).isLt
  unfold NoWrap at hnw18 hnwo hnwc
  unfold Apart at oc
  unfold SepH Apart at hsep
  refine X86.Eventually.mono (exitD hp hA) fun st' ⟨hpc, hsp, hsv, hw0, hw8, hw16, hlv, hst, hso⟩ => ?_
  rw [hrdi] at hw0 hw8 hw16 hso hst
  rw [hH] at hso
  have hptr : ptrOf m0 st'.data = g 18 := hw8
  refine ⟨hpc, hsp, ?_, ?_, fun h => absurd h (by omega), fun _ => ⟨⟨?_, ?_, ?_⟩, fun t ht => ?_⟩,
    fun q hq => (hlv q).trans (hkp q hq), ?_, hsv⟩
  · rw [hw0, h19]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (reg m0 .rdx).isLt).symm)
  · rw [hw16]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h20]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  · rw [hptr, hlv]
    exact hb18.lv
  · rw [hptr]
    exact hb18.nz
  · rw [hptr]
    exact hb18.born
  · rw [hptr, hst.word fun i hi hR => ?_]
    · exact hwd t ht
    · rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hR
      omega
  · rw [hptr]
    intro a ha
    by_cases hc : InRange (clOf m0) (64 * nOf m0) a
    · have hca : (a - clOf m0).toNat < 64 * nOf m0 := hc
      rw [inRange_iff (by omega)] at hc
      have hno : ¬InRange (outOf m0) 24 a := by
        rw [inRange_iff (by omega)]
        omega
      have he : clOf m0 + BitVec.ofNat 64 (a - clOf m0).toNat = a := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega
      rw [hst a hno, ← he]
      exact hcl _ hca
    · refine hso a fun h => ha ?_
      rcases h with h | h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inl h
      · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inl h))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact .inr (.inl ⟨by omega, h⟩)
        · exact absurd h hc
        · exact .inl h

end

end

end X86.Pilot.CovPass
