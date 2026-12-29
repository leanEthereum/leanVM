module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.ScanStep

/-!
# `quicksort`'s first partition: the unrolled loop's stores

`PQ`: the facts at the unrolled loop's store `j` (`q1` to `q4`). `a1_step`: the first word's side,
`is_less(cur[i], pivot)`, and its slot (`q1`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_sCut {ii : Nat} {b x y : Reg64} : FrameCut (sCut ii b x y) :=
  ⟨rfl, fun q hq => by simpa [sCut, scanCut] using hq⟩
theorem frameCut_q1 : FrameCut q1 := frameCut_sCut
theorem sCut_ro {ii : Nat} {b x y : Reg64} : (sCut ii b x y).ro = [1, 2, 3, 4, 6, 7, 8, 9, 10] := rfl
theorem sCut_born {ii : Nat} {b x y : Reg64} : (sCut ii b x y).born = [5, 11] := rfl

/-- A membership in a store cut's read-only or born regions. -/
local macro "sdec" : tactic =>
  `(tactic| first | decide | (rw [sCut_ro, sCut_born]; decide) | (rw [sCut_ro]; decide) | (rw [sCut_born]; decide))

/-- At the unrolled loop's store `j` (`q1` to `q4`) of its word `w = i + j - 1`: the scan's facts after
`w` words, with RDX at the loop's first word `i` (ghost 30) and RCX at `n - i` words, four lower at
`q4` (ghost 31); the word (ghost 35), the four words' sizes' addresses and the pivot's (ghosts 36 to
40), the pivot's size (ghost 56), the word's side (ghost 55) and its slot (ghost 57). -/
def PQW [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧ 1 ≤ ℓ ∧ Piv cur pp g ∧
    g 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ g 43 = sp ∧ g 44 = BitVec.ofNat 64 sizes.length ∧
    g 30 = g 22 + BitVec.ofNat 64 (8 * i) ∧
    g 31 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - i - if j = 4 then 4 else 0)) ∧
    g 32 = BitVec.ofNat 64 ((cur.take (i + j - 1)).filter q).length ∧
    g 34 = BitVec.ofNat 64 t ∧ (t = pp ∨ t = cur.length ∧ pp < i) ∧
    Parts m0 q cur.length (cur.take (i + j - 1)) d ∧
    g 33 = g 22 + BitVec.ofNat 64 (8 * (t - 3)) ∧ i + 4 ≤ t ∧ 1 ≤ j ∧ j ≤ 4 ∧
    g 35 = BitVec.ofNat 64 (cur.getD (i + j - 1) 0) ∧ g 36 = szA sp (cur.getD i 0) ∧
    g 37 = szA sp (cur.getD (i + 1) 0) ∧ g 38 = szA sp (cur.getD (i + 2) 0) ∧
    g 39 = szA sp (cur.getD (i + 3) 0) ∧ g 40 = szA sp (cur.getD pp 0) ∧
    g 56 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) ∧
    g 55 = Sort4.bitv (q (cur.getD (i + j - 1) 0)) ∧
    g 57 = reg m0 .rdx + BitVec.ofNat 64
      (8 * slot q cur.length (cur.take (i + j - 1)) (cur.getD (i + j - 1) 0))

/-- At the unrolled loop's store `j` (`q1` to `q4`) of the first partition. -/
abbrev PQ [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t j g d

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## An edge's ghosts, without evaluating them -/

omit [Host] in
/-- An edge's ghost `j` read off its substitution: `sv σ' j = s` is a syntactic check, so the kernel
never evaluates the edge's other ghosts. -/
theorem gOf_sv [Kraken.Labels] {σ' : List (Nat × Sym)} {E : Env} {j : Nat} {s : Sym}
    (h : sv σ' j = s) : gOf σ' E j = s.eval E := by
  show (sv σ' j).eval E = _
  rw [h]

omit [Host] in
theorem ev_ite [Kraken.Labels] {E : Env} (c : SBool) (a b : Sym) :
    (Sym.ite c a b).eval E = if c.eval E then a.eval E else b.eval E := rfl

/-- A cut's ghost `j` in its environment. -/
theorem ev_gvar {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (j : Nat) :
    (Sym.var j).eval (c.envAt k g d) = g j := rfl

/-! ## The unrolled loop's side -/

/-- **A store's regions** (`q1` to `q4`): the four words, their sizes' words and the pivot's (read
only), the slot. -/
theorem sCut_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ii : Nat} {rb rx ry : Reg64}
    {g : Nat → BitVec 64} {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp j : Nat}
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i + 4 ≤ cur.length) (hpp : pp < cur.length)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e37 : g 37 = szA sp (cur.getD (i + 1) 0))
    (e38 : g 38 = szA sp (cur.getD (i + 2) 0)) (e39 : g 39 = szA sp (cur.getD (i + 3) 0))
    (e40 : g 40 = szA sp (cur.getD pp 0))
    (e57 : g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hj : j < cur.length) :
    RegsOk σ S m0 (sCut ii rb rx ry) g ∧ BornApart (sCut ii rb rx ry) g := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by sdec) (by sdec) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 (sCut ii rb rx ry) 5 (g 30) (8 * 4)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 4) (by sdec) (by sdec) (by sdec) hi
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by sdec) (by sdec) (hw _ (by omega))
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e37]; exact size_regionOk hpre (by sdec) (by sdec) (hw _ (by omega))
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e38]; exact size_regionOk hpre (by sdec) (by sdec) (hw _ (by omega))
    | 9, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e39]; exact size_regionOk hpre (by sdec) (by sdec) (hw _ (by omega))
    | 10, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by sdec) (by sdec) (hw _ hpp)
    | 11, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 (sCut ii rb rx ry) 11 (g 57) (8 * 1)
      rw [e57]
      exact s_born hpre (by sdec) (by sdec) (by sdec) (by omega)
    | r + 12, hbr => cases hbr
  · simp only [sCut_born, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 11 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 30) (8 * 4) (g 57) (8 * 1)
    rw [e30, e22, e57, cur_addr]
    exact vs_apart hpre (by omega) (by omega) (by sdec) (by sdec)

/-- **The unrolled loop's first side**: `is_less(cur[i], pivot)`, its slot (`q1`). -/
theorem a1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) a1
      (Pq rt σ S m0 a1 (PA1 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) q1
        (Pq rt σ S m0 q1 (PQ L ℓ m0 sizes xs A cur B e c sp pp i t 1)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, -, ht, hparts⟩, e33, hi4⟩,
    e35, e36, e37, e38, e39, e40⟩ := _root_.id hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_a1
  set E := a1.envAt k g st.data with hE
  set q := qP sizes cur pp
  set x := cur.getD i 0
  have hwx := cur_word hpre hperm (getD_mem (show i < cur.length by omega))
  have hwp := cur_word hpre hperm (getD_mem hpv.1)
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (sizes.getD x 0) :=
    load_size' hpre (show E.regions[6]? = some (szA sp x, 8) by rw [← e36]; rfl) hkeep hwx.1
  have L10 : E.load 10 0 8 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
    load_size' hpre (show E.regions[10]? = some (szA sp (cur.getD pp 0), 8) by rw [← e40]; rfl)
      hkeep hwp.1
  have hless : Sort4.isLessV ((Sym.load 10 0 8).eval E) ((Sym.load 6 0 8).eval E)
      ((Sym.var 35).eval E) ((Sym.var 28).eval E) = q x := by
    rw [show (Sym.load 10 0 8).eval E = E.load 10 0 8 from rfl,
      show (Sym.load 6 0 8).eval E = E.load 6 0 8 from rfl, L6, L10,
      show (Sym.var 35).eval E = g 35 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e35, e28,
      isLessV_key sizes hwx.2 hwp.2 (size_lt hpre _) (size_lt hpre _)]
    rfl
  have hlr := List.length_eq_length_filter_add (l := cur.take i) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wA1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk' := keeps_leaf hpre hS hA frameCut_a1 hreg.bornVS hm (ww_of_edgeOkF okA1Q1).1
  have e17' := e17_edge hA okA1Q1
  set g' := gOf σA1Q1 E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44] → g' j = g j :=
    fix_of (by decide)
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  have g3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have g31 : (Sym.var 31).eval E = g 31 := rfl
  have lit8 : (Sym.lit 18446744073709551608).eval E = BitVec.ofNat 64 18446744073709551608 := rfl
  have e56' : g' 56 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
    (gOf_sv (σ' := σA1Q1) (j := 56) (s := .load 10 0 8) rfl).trans L10
  have e55' : g' 55 = Sort4.bitv (q x) := by
    rw [hg', gOf_sv (σ' := σA1Q1) (j := 55)
      (s := Sort4.lessBit (.load 10 0 8) (.load 6 0 8) (.var 35) (.var 28)) rfl,
      Sort4.eval_lessBit, hless]
  have e54' : g' 54 = if q x then reg m0 .rdx else
      reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (i + 1))) := by
    rw [hg', gOf_sv (σ' := σA1Q1) (j := 54) (s := Sym.ite (lessId (.load 10 0 8) (.load 6 0 8)
      (.var 35) (.var 28)) (.var 3) (add64 (.var 31) (.lit 18446744073709551608))) rfl,
      ev_ite, lessId_eval, hless, ev_add, g3, g31, lit8, e31,
      show cur.length - i = cur.length - (i + 1) + 1 by omega, sub8']
  have e57' : g' 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length (cur.take i) x) := by
    rw [hg', gOf_sv (σ' := σA1Q1) (j := 57) (s := add64 (Sym.ite (lessId (.load 10 0 8)
      (.load 6 0 8) (.var 35) (.var 28)) (.var 3) (add64 (.var 31) (.lit 18446744073709551608)))
      (.bin .mul .W64 (.var 32) (.lit 8))) rfl]
    simp only [ev_add, ev_ite, lessId_eval]
    rw [ev_mulLit (a := .var 32) (show (Sym.var 32).eval E = _ from e32), hless, g3, g31, lit8, slot]
    by_cases hq : q x
    · simp only [hq, ↓reduceIte]; rw [Nat.mul_comm]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [e31, show cur.length - i = cur.length - (i + 1) + 1 by omega, sub8', addr_add]
      congr 2
      omega
  have hP' : PQ L ℓ m0 sizes xs A cur B e c sp pp i t 1 g' st'.data := by
    have hfr : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
      frame_kept hpre hS hA frameCut_a1 hm wrA1 (a := a) ha
    have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
    simp only [List.length_append] at hlen
    have := (pre_parts hpre).2.2.2.2.2.2.1
    refine ⟨(hlf.keep hpre hfr).ghosts fl, hℓ0, hpv.ghosts fl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht,
      hparts.keep hpre (by simp) (by omega) hfr, ?_, hi4, le_rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_,
      e56', e55', e57'⟩ <;> rw [f _ (by decide)]
    exacts [e28, e43, e44, by rw [f 22 (by decide)]; exact e30, by simpa using e31, e32, e34,
      by rw [f 22 (by decide)]; exact e33, e35, e36, e37, e38, e39, e40]
  have hslot : slot q cur.length (cur.take i) x < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlf', -, -, e28', e43', -, e30', -, -, -, -, -, -, -, -, -, -, e36', e37', e38', e39',
    e40', -⟩ := _root_.id hP'
  obtain ⟨hreg', hba'⟩ := sCut_regs (ii := 164) (rb := .r12) (rx := .r13) (ry := .rbp) hpre hperm
    hlf'.1 e17' hlf'.2.1.1 e30' (by omega) hpv.1 e36' e37' e38' e39' e40' e57' hslot
  refine .done _ (.inl ⟨g', next_at (B := q1) hpre hS hA frameCut_a1 frameCut_q1 (by decide) hm hpc okA1Q1
    hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq) hP'⟩)
  set E' := q1.envAt k g' st'.data
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have h43' : E'.vars 43 = sp := (Coarsen.envAt_vars _ _ _ _ 43).trans e43'
  have hvc' : UsizesAt st'.data.dmem (g' 22) cur := by
    rw [hlf'.2.1.1]; exact (UsizesAt.split (UsizesAt.split hlf'.2.1.2.2.1).1).2
  have hr5' : E'.regions[5]? = some (g' 22 + BitVec.ofNat 64 (8 * i), 32) := by rw [← e30']; rfl
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := q1) rfl e17' hlf'.1 hk' q hq
  simp only [szAlS, dAl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact al_var (B' := q1) (r := 5) 32 rfl
  · rw [base_of (B := q1) (r := 6) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 0 8) h43' (load_cur (j := 0) hr5' hvc' (by omega))).trans e36'.symm
  · rw [base_of (B := q1) (r := 7) (j := 37) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 (8 * 1) 8) h43' (load_cur (j := 1) hr5' hvc' (by omega))).trans
      e37'.symm
  · rw [base_of (B := q1) (r := 8) (j := 38) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 (8 * 2) 8) h43' (load_cur (j := 2) hr5' hvc' (by omega))).trans
      e38'.symm
  · rw [base_of (B := q1) (r := 9) (j := 39) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 5 (8 * 3) 8) h43' (load_cur (j := 3) hr5' hvc' (by omega))).trans
      e39'.symm
  · rw [base_of (B := q1) (r := 10) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .var 28) h43' e28').trans e40'.symm
  · rw [base_of (B := q1) (r := 11) (j := 57) (n := 8) rfl, z0, BitVec.add_zero, e57']
    show (add64 (.var 54) (mul8 (.var 32))).eval E' = _
    rw [ev_add, ev_mul8, ev_gvar (c := q1) (g := g') (d := st'.data) 54,
      ev_gvar (c := q1) (g := g') (d := st'.data) 32, e54', f 32 (by decide), e32, ofNat_mul8', slot]
    by_cases hq : q x
    · simp only [hq, ↓reduceIte]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [addr_add]
      congr 2
      omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
