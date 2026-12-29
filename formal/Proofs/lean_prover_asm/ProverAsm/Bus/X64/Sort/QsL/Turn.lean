module

public import ProverAsm.Bus.X64.Sort.QsL.Part

/-!
# A Lomuto `quicksort`: a turn of the partition in memory

A turn's leaf writes (`turnW`): the gap takes the count's element and the count the turn's element `x`, or (the count
at the gap) the gap `x`; `x` the next element (region 1 from `sz`, unwritten) or, at the last turn, the copy (the
words ghosts `45` on). `turn_mem`: the slice `pre ++ p :: M` becomes `pre ++ p :: cyc M k gi x`. `x_key`: `x`'s key
as the turn reads it (`xW` of the key's word).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
/-- An element of `M` in the slice `pre ++ p :: M`. -/
theorem elem_M {d : DataMem} {pre M : List α} {p : α} (h : ElemsAt E.At s.sz d (reg m0 .rdi) (pre ++ p :: M))
    {r : Nat} (hr : r < M.length) :
    E.At d (reg m0 .rdi + BitVec.ofNat 64 (s.sz * (pre.length + 1 + r))) (M.getD r default) := by
  have := h (pre.length + 1 + r) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [show pre.length + 1 + r - pre.length = r + 1 by omega, List.getElem_cons_succ] at this
  rw [getD_eq hr]
  exact this

/-- **A turn's regions**: the gap (and the next element) at `gi`, the count's element at `kk`. -/
theorem turn_regs {eq last same : Bool} {σc : RtState} {pre : List α} {p : α} {ys M : List α}
    {gi kk : Nat} (hT : TurnSt s E rt S L σ xs m0 eq last g st.data σc pre p ys M gi kk)
    (h36 : same = false → g 36 = g 20 + BitVec.ofNat 64 (s.sz * (kk + 1))) :
    ((tcut s eq last same).envAt k g st.data).regions[1]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (s.sz * (pre.length + 1 + gi)), if last then s.sz else 2 * s.sz) ∧
      (same = false → ((tcut s eq last same).envAt k g st.data).regions[2]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (s.sz * (pre.length + 1 + kk)), s.sz)) := by
  set A := tcut s eq last same with hAdef
  set E0 := A.envAt k g st.data with hE0
  have hP := hT.part
  set v := reg m0 .rdi with hv
  have e : ∀ a b, a = b → v + BitVec.ofNat 64 a = v + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have a20 : g 20 = v + BitVec.ofNat 64 (s.sz * pre.length) := hP.v
  have hrs := tcut_rs s eq last same
  refine ⟨?_, fun h2 => ?_⟩
  · show (A.regions g)[1]? = _
    rw [Cut.regions_get, hrs, ← show g 31 = v + BitVec.ofNat 64 (s.sz * (pre.length + 1 + gi)) by
      rw [hT.gap, a20, addr_add]; exact e _ _ (by ring)]
    rfl
  have r2 : E0.regions[2]? = some (g 36, s.sz) := by
    show (A.regions g)[2]? = _; rw [Cut.regions_get, hrs, h2]; rfl
  rw [r2, h36 h2, a20, addr_add, e _ _ (show s.sz * pre.length + s.sz * (kk + 1) = s.sz * (pre.length + 1 + kk)
    by ring)]


omit [Host] [Inhabited α] in
/-- `x` from the bytes of an element `x` elsewhere. -/
theorem at_of_bytes {d d0 : DataMem} {a b : BitVec 64} {x : α} (hx : E.At d0 a x)
    (h : ∀ t < s.sz, d.get? (b + BitVec.ofNat 64 t) = d0.get? (a + BitVec.ofNat 64 t)) : E.At d b x :=
  E.moves _ _ _ _ _ hx h

/-- **A turn's memory**: the slice `pre ++ p :: M` takes `x` (the next element, or the copy at the last turn) at the
count `kk` and the count's element at the gap `gi`. -/
theorem turn_mem (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) {eq last same : Bool}
    (hA : AtP s k S σ xs m0 (tcut s eq last same) P g st) {σc : RtState} {pre : List α} {p : α} {ys M : List α}
    {gi kk : Nat} (hT : TurnSt s E rt S L σ xs m0 eq last g st.data σc pre p ys M gi kk)
    (hsame : same = true ↔ kk = gi) (h36 : same = false → g 36 = g 20 + BitVec.ofNat 64 (s.sz * (kk + 1)))
    {Sy : SState} (hm : Match ((tcut s eq last same).envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (limOf (tcut s eq last same)) = true) (hW : turnW s same last Sy.mem = true) :
    ElemsAt E.At s.sz st'.data.dmem (reg m0 .rdi)
      (pre ++ p :: cyc M kk gi (if last then ys.getD 0 default else M.getD (gi + 1) default)) := by
  set x := if last then ys.getD 0 default else M.getD (gi + 1) default with hxdef
  set A := tcut s eq last same with hAdef
  set E0 := A.envAt k g st.data with hE0
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen := part_len hP
  have hML : M.length = ys.length := hcy.len
  have hgi : gi < ys.length := hcy.hg
  have hkg : kk ≤ gi := hcy.hk
  have hsz8 := hs.sz8
  set P0 := pre.length + 1 with hP0
  set v := reg m0 .rdi with hv
  have e : ∀ a b, a = b → v + BitVec.ofNat 64 a = v + BitVec.ofNat 64 b := fun a b h => by rw [h]
  have hxl : s.sz * xs.length < 2 ^ 64 := by omega
  have ad : ∀ i, i ≤ s.sz * xs.length → (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    fun i hi => toNat_add_ofNat _ _ (by omega)
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  have a31 : g 31 = v + BitVec.ofNat 64 (s.sz * (P0 + gi)) := by
    rw [hT.gap, hP.v, off, addr_add]; exact e _ _ (by ring)
  have hrs := tcut_rs s eq last same
  set n1 := if last then s.sz else 2 * s.sz with hn1
  have r1 : E0.regions[1]? = some (g 31, n1) := by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl
  have hroom : gi + (if last then 1 else 2) ≤ ys.length := by
    cases hl' : last
    · have := (hT.next hl').1; simp; omega
    · have := (hT.fin hl').1; simp; omega
  have hn1' : n1 = s.sz * (if last then 1 else 2) := by rw [hn1]; split <;> ring
  have hn1s : s.sz ≤ n1 := by rw [hn1]; split <;> omega
  have hend1 : s.sz * (P0 + gi) + n1 ≤ s.sz * xs.length := by
    rw [hn1', ← Nat.mul_add]; exact mle _ _ (by omega)
  have hendk : s.sz * (P0 + kk) + s.sz ≤ s.sz * xs.length := by
    rw [← Nat.mul_succ]; exact mle _ _ (by omega)
  have a36 : same = false → E0.regions[2]? = some (v + BitVec.ofNat 64 (s.sz * (P0 + kk)), s.sz) :=
    (turn_regs hT h36).2
  have hmem0 : E0.mem0 = st.data.dmem := rfl
  have hvM : ∀ r, r < M.length → E.At st.data.dmem (v + BitVec.ofNat 64 (s.sz * (P0 + r))) (M.getD r default) :=
    fun r hr => elem_M hP.mem hr
  have hf : ∀ t < s.sz, (last || findWrite 1 (s.sz + t) Sy.mem == none) = true ∧
      (if same then findWrite 1 t Sy.mem == some (xW s last (t / 8), t % 8)
      else findWrite 1 t Sy.mem == some (.load 2 (8 * (t / 8)) 8, t % 8) &&
        findWrite 2 t Sy.mem == some (xW s last (t / 8), t % 8)) = true := fun t ht => by
    have := List.all_eq_true.mp hW t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true] at this
    exact this
  -- `x` where it is written
  have hxw : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, E0.regions[r]? = some (b, n) → s.sz ≤ n →
      (∀ t < s.sz, findWrite r t Sy.mem = some (xW s last (t / 8), t % 8)) → E.At st'.data.dmem b x := by
    intro r b n hr hn hfw
    cases hl' : last
    · have hr' : gi + 1 < M.length := by have := (hT.next hl').1; omega
      have hpx := hvM (gi + 1) hr'
      have hc := copy_bytes hm.mem hr r1 (o := 0) (o' := s.sz) (sz := s.sz) (by omega)
        (by rw [hn1, hl']; simp; omega) (hA.wf.mapped _ _ _ r1) (fun t ht => by
          rw [Nat.zero_add, hfw t ht, hl']; rfl)
      have hx' : x = M.getD (gi + 1) default := by rw [hxdef, hl']; rfl
      rw [hx']
      refine at_of_bytes hpx fun t ht => ?_
      have := hc t ht
      rw [Nat.zero_add, hmem0, a31, addr_add] at this
      rw [this, addr_add]
      exact congrArg _ (e _ _ (by ring))
    · obtain ⟨d0, a, hx0, hb0⟩ := hT.copy
      have hx' : x = ys.getD 0 default := by rw [hxdef, hl']; rfl
      rw [hx']
      refine at_of_bytes hx0 fun t ht => ?_
      rw [hm.mem r b n hr t (by omega), hb0 t ht]
      unfold memByte
      rw [hfw t ht, hl']
      rfl
  -- the bytes kept: outside the frame, region 1 and region 2
  have hso := hm.sameOutside_within hA.wf hw
  have hlim := limOf_tcut s eq last same
  have hkeep : ∀ i, i < s.sz * xs.length → ¬(s.sz * (P0 + gi) ≤ i ∧ i < s.sz * (P0 + gi) + n1) →
      (same = true ∨ ¬(s.sz * (P0 + kk) ≤ i ∧ i < s.sz * (P0 + kk) + s.sz)) →
      st'.data.dmem.get? (v + BitVec.ofNat 64 i) = st.data.dmem.get? (v + BitVec.ofNat 64 i) := by
    intro i hi h1 h2
    refine hso _ fun ⟨q, hq, b, n, hb, hq1, hq2⟩ => ?_
    rw [hlim] at hq
    have ai := ad i (by omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · have hfr : Qs.Fr 96 m0 (v + BitVec.ofNat 64 i) :=
        fr_of hpre hS hA (tcut_rs0 s eq last same) rfl le_rfl hb hq1 hq2
      have hsl : Sl s.sz xs m0 (v + BitVec.ofNat 64 i) := by
        unfold Sl; rw [← hv, inRange_iff (by omega), ai]; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      rw [a31, ad (s.sz * (P0 + gi)) (by omega), ai] at hq1 hq2
      exact h1 ⟨by omega, by omega⟩
    · cases hsm : same
      · rw [hsm] at hq; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [a36 hsm] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at hq1 hq2
        rw [ad (s.sz * (P0 + kk)) (by omega), ai] at hq1 hq2
        rcases h2 with h2 | h2
        · rw [hsm] at h2; cases h2
        · exact h2 ⟨by omega, by omega⟩
      · rw [hsm] at hq; simp at hq
  -- the whole slice
  have hsplit := (ElemsAt.append (A := pre ++ [p]) (B := M)).mp (by simpa using hP.mem)
  have hw0 : off v (s.sz * (pre ++ [p]).length) = v + BitVec.ofNat 64 (s.sz * P0) := by simp [off, hP0]
  have hpre' : ElemsAt E.At s.sz st'.data.dmem v (pre ++ [p]) :=
    ElemsAt.of_eq E.moves.local hsplit.1 fun i hi => by
      have hi' : i < s.sz * P0 := by simpa [hP0] using hi
      have : s.sz * P0 ≤ s.sz * (P0 + kk) := mle _ _ (by omega)
      have : s.sz * P0 ≤ s.sz * (P0 + gi) := mle _ _ (by omega)
      exact hkeep i (by have := mle P0 xs.length (by omega); omega) (fun h => by omega) (.inr fun h => by omega)
  have hM' : ElemsAt E.At s.sz st'.data.dmem (v + BitVec.ofNat 64 (s.sz * P0)) (cyc M kk gi x) := by
    have hM0 : ElemsAt E.At s.sz st.data.dmem (v + BitVec.ofNat 64 (s.sz * P0)) M := by
      have := hsplit.2; rwa [hw0] at this
    have ab : ∀ r t, v + BitVec.ofNat 64 (s.sz * P0) + BitVec.ofNat 64 (s.sz * r + t) =
        v + BitVec.ofNat 64 (s.sz * (P0 + r) + t) := fun r t => by rw [addr_add]; exact e _ _ (by ring)
    refine ElemsAt.cyc E.moves (by omega) (by omega) hM0 (fun hne t ht => ?_) ?_ (fun r hr hrg hrk t ht => ?_)
    · -- the gap takes the count's element
      have h2 : same = false := by cases h : same; rfl; exact absurd (hsame.mp h).symm hne
      have hc := copy_bytes hm.mem r1 (a36 h2) (o := 0) (o' := 0) (sz := s.sz) (by omega) (by omega)
        (hA.wf.mapped _ _ _ (a36 h2)) (fun t ht => by
          have := (hf t ht).2
          rw [h2] at this
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
          simpa using this.1) t ht
      rw [ab, ab, ← addr_add]
      rw [a31, Nat.zero_add] at hc
      rw [hc, hmem0, addr_add]
    · -- `x` at the count
      rw [off, addr_add, e _ _ (show s.sz * P0 + s.sz * kk = s.sz * (P0 + kk) by ring)]
      cases hsm : same
      · exact hxw (a36 hsm) le_rfl fun t ht => by
          have := (hf t ht).2
          rw [hsm] at this
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at this
          exact this.2
      · have := hsame.mp hsm
        subst this
        rw [← a31]
        exact hxw r1 hn1s fun t ht => by
          have := (hf t ht).2
          rw [hsm] at this
          simpa using this
    · -- the others
      rw [ab]
      have hrl : r < ys.length := by rw [← hML]; exact hr
      by_cases hn : r = gi + 1 ∧ last = false
      · -- the next element: region 1 from `sz`, not written
        obtain ⟨rfl, hl'⟩ := hn
        have hnone : findWrite 1 (s.sz + t) Sy.mem = none := by
          have := (hf t ht).1
          simpa [hl'] using this
        have hb := hm.mem 1 _ _ r1 (s.sz + t) (by rw [hn1, hl']; simp; omega)
        unfold memByte at hb
        rw [hnone] at hb
        rw [show v + BitVec.ofNat 64 (s.sz * (P0 + (gi + 1)) + t) = g 31 + BitVec.ofNat 64 (s.sz + t) by
          rw [a31, addr_add]; exact e _ _ (by ring)]
        exact hb
      · have hr1 : s.sz * (P0 + r) + s.sz ≤ s.sz * xs.length := by
          rw [← Nat.mul_succ]; exact mle _ _ (by omega)
        refine hkeep _ (by omega) (fun h => ?_) (.inr fun h => ?_)
        · -- not the gap nor the next element
          rcases Nat.lt_or_ge r gi with hlt | hge
          · have := mle (P0 + r + 1) (P0 + gi) (by omega); rw [Nat.mul_succ] at this; omega
          · rcases Nat.lt_or_ge (gi + 1) r with hlt' | hge'
            · have := mle (P0 + gi + 2) (P0 + r) (by omega)
              have := hn1'
              rw [show P0 + gi + 2 = P0 + gi + 1 + 1 from rfl, Nat.mul_succ, Nat.mul_succ] at *
              split at this <;> omega
            · obtain rfl : r = gi + 1 := by omega
              have hl' : last = true := by cases hl : last; exact absurd ⟨rfl, hl⟩ hn; rfl
              rw [hn1, hl'] at h
              simp only [↓reduceIte] at h
              have := mle (P0 + gi + 1) (P0 + (gi + 1)) (by omega)
              rw [Nat.mul_succ] at this; omega
        · -- not the count's element
          rcases Nat.lt_or_ge r kk with hlt | hge
          · have := mle (P0 + r + 1) (P0 + kk) (by omega); rw [Nat.mul_succ] at this; omega
          · have := mle (P0 + kk + 1) (P0 + r) (by omega); rw [Nat.mul_succ] at this; omega
  have := (ElemsAt.append (A := pre ++ [p]) (B := cyc M kk gi x)).mpr ⟨hpre', by rw [hw0]; exact hM'⟩
  simpa using this

end

end

end ProverAsm.Bus.X64.Sort.QsL
