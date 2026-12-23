module

public import ProverAsm.Bus.X64.Sort.QsK.Turns

/-!
# The 16-byte quicksorts: a partition's start

`pl_mem`: the pivot `cur[i]` swaps to `v[0]` (the leaf's writes `plW`), the slice `pre ++ swapL cur 0 i`.
`pl_step`: from a partition's start (`pcOf`) to the unrolled loop's first turn, the partition of `ys`, the slice after
the pivot, begun (`cyc_init`), `v[1]` in the copy.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

theorem pc_rs (s : Shape) (i r : Nat) (o : Int) :
    (pc s i r o).rs = rs0 s ++ [(20, 32)] ++ (if r = 2 then [(29, 16)] else []) := rfl

/-- A partition's start's writable bytes. -/
theorem limOf_pc (s : Shape) (i r : Nat) (o : Int) :
    limOf (pc s i r o) = [(0, 0, s.F), (1, 0, 32)] ++ (if r = 2 then [(2, 0, 16)] else []) := by
  unfold limOf
  rw [pc_rs, show (pc s i r o).ro = [] from rfl]
  by_cases h : r = 2 <;> simp [h, rs0, List.zipIdx]

section
variable [Host] {Le : T → T → Prop} {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {s : Shape} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The pivot to `v[0]`**: the pivot `cur[i]` at `PosK r o i`, the leaf's writes `plW`; the slice
`pre ++ swapL cur 0 i`. -/
theorem pl_mem (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) {i0 r : Nat} {o : Int}
    (hA : AtK s k S σ xs m0 (pc s i0 r o) P g st) {Sy : SState}
    (hm : Match ((pc s i0 r o).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (pc s i0 r o)) = true) (hW : plW r o.toNat Sy.mem = true)
    {pre cur : List T} {i : Nat} (hpos : PosK r o i) (hi : i < cur.length) (h2 : 2 ≤ cur.length)
    (hlen : pre.length + cur.length = xs.length) (e20 : g 20 = off (reg m0 .rdi) (16 * pre.length))
    (e29 : r = 2 → g 29 = g 20 + BitVec.ofNat 64 (16 * i))
    (hv : ElemsAt PairAt 16 st.data.dmem (reg m0 .rdi) (pre ++ cur)) :
    ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (pre ++ swapL cur 0 i) := by
  set A := pc s i0 r o with hAdef
  set E := A.envAt k g st.data with hE
  set w := reg m0 .rdi with hw'
  set P0 := pre.length with hP0
  have hlb := len_bound hpre
  have hend : w.toNat + 16 * xs.length < 2 ^ 64 := slice_end hpre.1.1
  have e : ∀ a b, a = b → w + BitVec.ofNat 64 a = w + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have ad : ∀ a, a ≤ 16 * xs.length → (w + BitVec.ofNat 64 a).toNat = w.toNat + a :=
    fun a h => toNat_add_ofNat _ _ (by omega)
  have r1 : E.regions[1]? = some (w + BitVec.ofNat 64 (16 * P0), 32) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, pc_rs]; simp [rs0, e20, off]
  have r2 : r = 2 → E.regions[2]? = some (w + BitVec.ofNat 64 (16 * (P0 + i)), 16) := fun h => by
    show (A.regions g)[2]? = _
    rw [Cut.regions_get, pc_rs, ite_eq_left h]
    simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
    rw [e29 h, e20, off, addr_add, Nat.mul_add]
  have hf : ∀ t < 16, findWrite 1 t Sy.mem = some (.load r (o.toNat + 8 * (t / 8)) 8, t % 8) ∧
      (r = 1 ∧ o.toNat = 0 ∨ findWrite r (o.toNat + t) Sy.mem = some (.load 1 (8 * (t / 8)) 8, t % 8)) ∧
      (r = 1 ∧ o.toNat = 16 ∨ findWrite 1 (16 + t) Sy.mem = none) := fun t ht => by
    have := List.all_eq_true.mp hW t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- the pivot's region
  have hpr : ∃ b n, E.regions[r]? = some (b, n) ∧ o.toNat + 16 ≤ n ∧
      b + BitVec.ofNat 64 o.toNat = w + BitVec.ofNat 64 (16 * (P0 + i)) := by
    rcases hpos with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hi1⟩
    · exact ⟨_, _, r2 rfl, by simp, by simp⟩
    · refine ⟨_, _, r1, by omega, ?_⟩
      rw [addr_add]; exact e _ _ (by omega)
  obtain ⟨b, n, hrb, hon, hbo⟩ := hpr
  have hmapr := hA.wf.mapped _ _ _ hrb
  have hmap1 := hA.wf.mapped _ _ _ r1
  -- the bytes kept
  have hso := hm.sameOutside_within hA.wf hw
  have hkeep : ∀ a, a < 16 * xs.length → ¬(16 * P0 ≤ a ∧ a < 16 * P0 + 32) →
      (r = 2 → ¬(16 * (P0 + i) ≤ a ∧ a < 16 * (P0 + i) + 16)) →
      st'.data.dmem.get? (w + BitVec.ofNat 64 a) = st.data.dmem.get? (w + BitVec.ofNat 64 a) := by
    intro a ha h1 h2'
    refine hso _ fun ⟨q, hq, bq, nq, hb, hq1, hq2⟩ => ?_
    rw [limOf_pc] at hq
    have aa := ad a (by omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr s.F m0 (w + BitVec.ofNat 64 a) := fr_of hpre hS hA rfl rfl le_rfl hb hq1 hq2
      have hsl : Sl 16 xs m0 (w + BitVec.ofNat 64 a) := by
        unfold Sl; rw [← hw', inRange_iff (by omega), aa]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [ad (16 * P0) (by omega), aa] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · by_cases hr2 : r = 2
      · rw [ite_eq_left hr2, List.mem_singleton] at hq
        subst hq
        rw [r2 hr2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        rw [ad (16 * (P0 + i)) (by omega), aa] at hq1 hq2
        exact h2' hr2 ⟨by omega, by omega⟩
      · rw [ite_eq_right hr2] at hq; simp at hq
  have hcur := (ElemsAt.append.mp hv).2
  rw [show off w (16 * pre.length) = w + BitVec.ofNat 64 (16 * P0) from rfl] at hcur
  have ab : ∀ j t, w + BitVec.ofNat 64 (16 * P0) + BitVec.ofNat 64 (16 * j + t) =
      w + BitVec.ofNat 64 (16 * (P0 + j) + t) := fun j t => by rw [addr_add]; exact e _ _ (by ring)
  have hmem0 : E.mem0 = st.data.dmem := rfl
  -- `v[0]` takes the pivot
  have h0 : ∀ t < 16, st'.data.dmem.get? (w + BitVec.ofNat 64 (16 * P0) + BitVec.ofNat 64 (16 * 0 + t)) =
      st.data.dmem.get? (w + BitVec.ofNat 64 (16 * P0) + BitVec.ofNat 64 (16 * i + t)) := fun t ht => by
    have := copy_bytes hm.mem r1 hrb (o := 0) (o' := o.toNat) (sz := 16) (by omega) hon hmapr
      (fun t ht => by rw [Nat.zero_add]; exact (hf t ht).1) t ht
    rw [Nat.zero_add] at this
    rw [Nat.mul_zero, Nat.zero_add, this, hmem0, ← addr_add, hbo, ab, addr_add]
  have hswap := ElemsAt.swap pairAt_moves (i := 0) (j := i) (by omega) hi hcur h0 (fun t ht => ?_)
    (fun j hj hj0 hji t ht => ?_)
  · rw [← swapL_eq (by omega) hi] at hswap
    refine ElemsAt.append.mpr ⟨ElemsAt.of_eq pairAt_local (ElemsAt.append.mp hv).1 fun a ha => ?_, ?_⟩
    · exact hkeep a (by omega) (fun h => by omega) (fun _ h => by omega)
    · exact hswap
  · -- the pivot's place takes `v[0]`
    by_cases hi0 : i = 0
    · subst hi0; exact h0 t ht
    · have hro : ¬(r = 1 ∧ o.toNat = 0) := fun ⟨h1, ho⟩ => by
        rcases hpos with ⟨h, -, -⟩ | ⟨-, ho', -⟩
        · omega
        · omega
      have := copy_bytes hm.mem hrb r1 (o := o.toNat) (o' := 0) (sz := 16) hon (by omega) hmap1
        (fun t ht => by rw [Nat.zero_add]; exact (hf t ht).2.1.resolve_left hro) t ht
      rw [Nat.zero_add] at this
      rw [ab i t, ← addr_add, ← hbo, addr_add, this, hmem0, Nat.mul_zero, Nat.zero_add]
  · -- the others
    have hjl : j < cur.length := hj
    by_cases hj1 : j = 1
    · subst hj1
      have hnone : findWrite 1 (16 + t) Sy.mem = none := by
        rcases (hf t ht).2.2 with ⟨rfl, ho⟩ | h
        · rcases hpos with ⟨h, -, -⟩ | ⟨-, ho', -⟩
          · cases h
          · exact absurd (show i = 1 by omega) (Ne.symm hji)
        · exact h
      have hb := hm.mem 1 _ _ r1 (16 + t) (by omega)
      unfold memByte at hb
      rw [hnone] at hb
      rw [ab, show 16 * (P0 + 1) + t = 16 * P0 + (16 + t) by ring, ← addr_add]
      exact hb
    · rw [ab]
      exact hkeep _ (by
        have := Nat.mul_le_mul_left 16 (show P0 + j + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; omega)
        (fun h => by omega) (fun _ h => by
          have : j ≠ i := hji
          omega)

end

end

end ProverAsm.Bus.X64.Sort.QsK
