module

public import ProverAsm.Bus.X64.Sort.QsK.Start
public import ProverAsm.Bus.X64.Sort.Qs.Rec

/-!
# The 16-byte quicksorts: after the partition

At `fs` or `fe` the slice is `pre ++ p :: M'`, `M'` split at the count `kk`. The pivot goes back to the count
(`fn_mem`): the slice `pre ++ V`, `V = swapL (p :: M') 0 kk` (`pivot_split`): the left part `V[0..kk)`, the pivot,
the right part.

- `fe_step`: the equal partition's left part is done (every element equal to the pivot, `done_eq`); the loop goes on
  with the right part, no ancestor pivot, at the loop's head or the small sort.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- `fs`' or `fe`'s writable bytes. -/
theorem limOf_fnC (s : Shape) (eq zero : Bool) :
    limOf (fnC s eq zero) = [(0, 0, s.F), (1, 0, 16)] ++ (if zero then [] else [(2, 0, 16)]) := by
  have hro : (fnC s eq zero).ro = [] := by cases eq <;> rfl
  unfold limOf
  rw [fnC_rs, hro]
  cases zero <;> simp [rs0, List.zipIdx]

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {s : Shape}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- `fs`' or `fe`'s regions: `v[0]`, the element at the count. -/
theorem fn_regs {eq zero : Bool} (hA : AtK s k S σ xs m0 (fnC s eq zero) P g st) {kk : Nat}
    (e30 : g 30 = BitVec.ofNat 64 kk) (hk : 16 * kk < 2 ^ 64) :
    ((fnC s eq zero).envAt k g st.data).regions[1]? = some (g 20, 16) ∧
      (zero = false → ((fnC s eq zero).envAt k g st.data).regions[2]? = some (g 20 + BitVec.ofNat 64 (16 * kk), 16)) := by
  refine ⟨by show ((fnC s eq zero).regions g)[1]? = _; rw [Cut.regions_get, fnC_rs]; cases zero <;> rfl, fun hz => ?_⟩
  have r2 : ((fnC s eq zero).envAt k g st.data).regions[2]? = some (g 40, 16) := by
    show ((fnC s eq zero).regions g)[2]? = _; rw [Cut.regions_get, fnC_rs, hz]; rfl
  have hl : (fnC s eq zero).S.aliases.lookup cntA = some (2, 0) := by
    show (fnC s eq zero).aliases.lookup _ = _
    subst hz; cases eq <;> simp [fnC, fin, List.lookup, cntA, bin_ne_var]
  have h := hA.m.aliases _ _ _ hl
  rw [Env.base_eq r2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  rw [r2, ← h]
  show some (BinOp.apply .add .W64 (g 20) (BinOp.apply .shl .W64 (g 30) (BitVec.ofNat 64 4)), 16) = _
  rw [shl4, e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- **The pivot back to the count**: the slice `pre ++ swapL (p :: M') 0 kk`. -/
theorem fn_mem (C : Code s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S) {eq zero : Bool}
    (hA : AtK s k S σ xs m0 (fnC s eq zero) P g st) {Sy : SState}
    (hm : Match ((fnC s eq zero).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (fnC s eq zero)) = true) (hW : swapW zero Sy.mem = true)
    {pre cur : List T} {kk : Nat} (hkl : kk < cur.length) (hz : zero = true ↔ kk = 0)
    (hlen : pre.length + cur.length = xs.length) (e20 : g 20 = off (reg m0 .rdi) (16 * pre.length))
    (e30 : g 30 = BitVec.ofNat 64 kk) (hv : ElemsAt PairAt 16 st.data.dmem (reg m0 .rdi) (pre ++ cur)) :
    ElemsAt PairAt 16 st'.data.dmem (reg m0 .rdi) (pre ++ swapL cur 0 kk) := by
  set A := fnC s eq zero with hAdef
  set E := A.envAt k g st.data with hE
  set w := reg m0 .rdi with hw'
  set P0 := pre.length with hP0
  have hlb := len_bound hpre
  have hend : w.toNat + 16 * xs.length < 2 ^ 64 := slice_end hpre.1.1
  have e : ∀ a b, a = b → w + BitVec.ofNat 64 a = w + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have ad : ∀ a, a ≤ 16 * xs.length → (w + BitVec.ofNat 64 a).toNat = w.toNat + a :=
    fun a h => toNat_add_ofNat _ _ (by omega)
  obtain ⟨r1, r2⟩ := fn_regs hA e30 (by omega)
  rw [e20] at r1 r2
  have r2' : zero = false → E.regions[2]? = some (w + BitVec.ofNat 64 (16 * (P0 + kk)), 16) := fun h => by
    rw [r2 h, off, addr_add, Nat.mul_add]
  have hf : ∀ t < 16, (if zero then findWrite 1 t Sy.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)
      else findWrite 1 t Sy.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
        findWrite 2 t Sy.mem == some (.load 1 (8 * (t / 8)) 8, t % 8)) = true := fun t ht =>
    List.all_eq_true.mp hW t (List.mem_range.2 ht)
  have hso := hm.sameOutside_within hA.wf hw
  have hmem0 : E.mem0 = st.data.dmem := rfl
  have hmap1 := hA.wf.mapped _ _ _ r1
  -- the bytes kept
  have hkeep : ∀ a, a < 16 * xs.length → ¬(16 * P0 ≤ a ∧ a < 16 * P0 + 16) →
      (zero = false → ¬(16 * (P0 + kk) ≤ a ∧ a < 16 * (P0 + kk) + 16)) →
      st'.data.dmem.get? (w + BitVec.ofNat 64 a) = st.data.dmem.get? (w + BitVec.ofNat 64 a) := by
    intro a ha h1 h2'
    refine hso _ fun ⟨q, hq, bq, nq, hb, hq1, hq2⟩ => ?_
    rw [limOf_fnC] at hq
    have aa := ad a (by omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr s.F m0 (w + BitVec.ofNat 64 a) :=
        fr_of hpre hS hA (by rw [fnC_rs]; rfl) rfl le_rfl hb hq1 hq2
      have hsl : Sl 16 xs m0 (w + BitVec.ofNat 64 a) := by
        unfold Sl; rw [← hw', inRange_iff (by omega), aa]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [off, ad (16 * P0) (by omega), aa] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · by_cases hz2 : zero = true
      · simp [hz2] at hq
      · have hz' : zero = false := by simpa using hz2
        simp only [hz', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [r2' hz'] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        rw [ad (16 * (P0 + kk)) (by omega), aa] at hq1 hq2
        exact h2' hz' ⟨by omega, by omega⟩
  obtain ⟨hpv, hcur⟩ := ElemsAt.append.mp hv
  have hpre' : ElemsAt PairAt 16 st'.data.dmem w pre :=
    ElemsAt.of_eq pairAt_local hpv fun a ha => hkeep a (by omega) (fun h => by omega) (fun _ h => by omega)
  by_cases hz2 : zero = true
  · -- the count `0`: `v[0]` copied to itself
    have hk0 : kk = 0 := hz.mp hz2
    subst hk0
    rw [swapL_eq (by omega) (by omega)]
    simp only [List.set_getElem_self]
    refine ElemsAt.append.mpr ⟨hpre', ElemsAt.of_eq pairAt_local hcur fun a ha => ?_⟩
    rw [off, addr_add]
    by_cases ha16 : a < 16
    · have hc := copy_bytes hm.mem r1 r1 (o := 0) (o' := 0) (sz := 16) (by omega) (by omega) hmap1 (fun t ht => by
        have := hf t ht
        simp only [hz2, ↓reduceIte, beq_iff_eq] at this
        rw [Nat.zero_add, Nat.zero_add]; exact this) a ha16
      rw [Nat.zero_add] at hc
      rw [off, addr_add] at hc
      rw [hc, hmem0]
    · exact hkeep _ (by omega) (fun h => by omega) (fun h => absurd h (by simp [hz2]))
  · have hz' : zero = false := by simpa using hz2
    have hk1 : kk ≠ 0 := fun h => hz2 (hz.mpr h)
    have r2'' := r2' hz'
    have hmap2 := hA.wf.mapped _ _ _ r2''
    have hf' : ∀ t < 16, findWrite 1 t Sy.mem = some (.load 2 (8 * (t / 8)) 8, t % 8) ∧
        findWrite 2 t Sy.mem = some (.load 1 (8 * (t / 8)) 8, t % 8) := fun t ht => by
      have := hf t ht
      simp only [hz', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
      exact this
    have ab : ∀ j t, off w (16 * P0) + BitVec.ofNat 64 (16 * j + t) = w + BitVec.ofNat 64 (16 * (P0 + j) + t) :=
      fun j t => by rw [off, addr_add]; exact e _ _ (by ring)
    have r1' : E.regions[1]? = some (w + BitVec.ofNat 64 (16 * (P0 + 0)), 16) := by rw [r1, off]; rfl
    have hsw := ElemsAt.swap pairAt_moves (d' := st'.data.dmem) (i := 0) (j := kk) (by omega) hkl hcur
      (fun t ht => ?_) (fun t ht => ?_)
      (fun j hj hj0 hjk t ht => ?_)
    · rw [← swapL_eq (by omega) hkl] at hsw
      exact ElemsAt.append.mpr ⟨hpre', hsw⟩
    · have hc := copy_bytes hm.mem r1' r2'' (o := 0) (o' := 0) (sz := 16) (by omega) (by omega) hmap2
        (fun t ht => by rw [Nat.zero_add, Nat.zero_add]; exact (hf' t ht).1) t ht
      rw [ab, ab, ← addr_add, ← addr_add]
      simp only [Nat.zero_add] at hc
      rw [hc, hmem0]
    · have hc := copy_bytes hm.mem r2'' r1' (o := 0) (o' := 0) (sz := 16) (by omega) (by omega) hmap1
        (fun t ht => by rw [Nat.zero_add, Nat.zero_add]; exact (hf' t ht).2) t ht
      rw [ab, ab, ← addr_add, ← addr_add]
      simp only [Nat.zero_add] at hc
      rw [hc, hmem0]
    · rw [ab]
      exact hkeep _ (by
        have := Nat.mul_le_mul_left 16 (show P0 + j + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; omega)
        (fun h => by omega) (fun _ h => by omega)

end

end

end ProverAsm.Bus.X64.Sort.QsK
