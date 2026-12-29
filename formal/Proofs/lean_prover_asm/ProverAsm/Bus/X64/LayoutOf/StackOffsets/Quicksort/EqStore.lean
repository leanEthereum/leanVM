module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqScan

/-!
# `quicksort`'s equal partition: the unrolled loop's first three stores

`e1_step`: the first word's side `!is_less(cur[pp], cur[i])` and its slot (`r1`). `r_next`: a store
and the next word's side (`r1` to `r3`, instances `r1_step` to `r3_step`). As `a1_step` and
`q_next`, with the scan's regions one higher (region 5 holds the pivot's word).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- `!is_less(x, y)` as the equal partition's later compares compute it, `sa`, `sb` the sizes of `y`
and `x`: `!(sa < sb)` when the sizes differ, else `!(x < y)`. -/
def leN (sa sb x y : Sym) : Sym :=
  .ite (.cmp .eq .W64 sa sb) (Sort4.bit32 (.not (.cmp .ult .W64 x y)))
    (Sort4.bit32 (.not (.cmp .ult .W64 sa sb)))

/-- `!is_less(x, y)` as the equal partition's first compare computes it. -/
def leN1 (sa sb x y : Sym) : Sym :=
  .ite (.not (.cmp .eq .W64 sa sb)) (Sort4.bit32 (.not (.cmp .ult .W64 sa sb)))
    (Sort4.bit32 (.not (.cmp .ult .W64 x y)))

section
variable [Kraken.Labels] {E : Env}

theorem eval_leN (sa sb x y : Sym) :
    (leN sa sb x y).eval E =
      Sort4.bitv (!Sort4.isLessV (sa.eval E) (sb.eval E) (x.eval E) (y.eval E)) := by
  unfold leN Sort4.isLessV
  simp only [Sym.eval, SBool.eval, Sort4.eval_bit32, CmpOp.apply, low]
  by_cases h : sa.eval E = sb.eval E <;> simp [h, BitVec.ult]

theorem eval_leN1 (sa sb x y : Sym) :
    (leN1 sa sb x y).eval E =
      Sort4.bitv (!Sort4.isLessV (sa.eval E) (sb.eval E) (x.eval E) (y.eval E)) := by
  unfold leN1 Sort4.isLessV
  simp only [Sym.eval, SBool.eval, Sort4.eval_bit32, CmpOp.apply, low]
  by_cases h : sa.eval E = sb.eval E <;> simp [h, BitVec.ult]

end

theorem frameCut_rCut {ii : Nat} {b x y : Reg64} : FrameCut (rCut ii b x y) :=
  ⟨rfl, fun q hq => by simpa [rCut, eCut] using hq⟩
theorem rCut_ro {ii : Nat} {b x y : Reg64} : (rCut ii b x y).ro = [1, 2, 3, 4, 7, 8, 9, 10, 11] := rfl
theorem rCut_born {ii : Nat} {b x y : Reg64} : (rCut ii b x y).born = [5, 6, 12] := rfl
theorem rCut_rs {ii : Nat} {b x y : Reg64} :
    (rCut ii b x y).rs = rs0 ++ [(26, 8), (30, 32), (36, 8), (37, 8), (38, 8), (39, 8), (40, 8),
      (57, 8)] := rfl

/-- A membership in a store cut's read-only or born regions. -/
local macro "rdec" : tactic =>
  `(tactic| first | decide | (rw [rCut_ro, rCut_born]; decide) | (rw [rCut_ro]; decide) |
    (rw [rCut_born]; decide) | (rw [rCut_rs]; rfl))

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The equal partition's compare is its side**: `!is_less(cur[pp], x)`. -/
theorem le_key (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {cur : List Nat} {pp x : Nat}
    (hx : x < 2 ^ 64) (hp : cur.getD pp 0 < 2 ^ 64) :
    Sort4.bitv (!Sort4.isLessV (BitVec.ofNat 64 (sizes.getD x 0))
      (BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0)) (BitVec.ofNat 64 (cur.getD pp 0))
      (BitVec.ofNat 64 x)) = Sort4.bitv (qE sizes cur pp x) := by
  rw [isLessV_key sizes hp hx (size_lt hpre _) (size_lt hpre _)]
  rfl

/-- **A store's regions** (`r1` to `r4`): the pivot's word, the four words apart from it, their
sizes' words and the pivot's (read only), the slot. -/
theorem rCut_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ii : Nat} {rb rx ry : Reg64}
    {g : Nat → BitVec 64} {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp j : Nat} (hpv : Piv cur pp g)
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i + 4 ≤ cur.length)
    (hd : i + 4 ≤ pp ∨ pp < i)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e37 : g 37 = szA sp (cur.getD (i + 1) 0))
    (e38 : g 38 = szA sp (cur.getD (i + 2) 0)) (e39 : g 39 = szA sp (cur.getD (i + 3) 0))
    (e40 : g 40 = szA sp (cur.getD pp 0))
    (e57 : g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hj : j < cur.length) :
    RegsOk σ S m0 (rCut ii rb rx ry) g ∧ BornApart (rCut ii rb rx ry) g := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpp := hpv.1
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by rdec) (by rdec) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 (rCut ii rb rx ry) 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by rdec) (by rdec) (by rdec) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 (rCut ii rb rx ry) 6 (g 30) (8 * 4)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 4) (by rdec) (by rdec) (by rdec) hi
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by rdec) (by rdec) (hw _ (by omega))
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e37]; exact size_regionOk hpre (by rdec) (by rdec) (hw _ (by omega))
    | 9, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e38]; exact size_regionOk hpre (by rdec) (by rdec) (hw _ (by omega))
    | 10, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e39]; exact size_regionOk hpre (by rdec) (by rdec) (hw _ (by omega))
    | 11, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by rdec) (by rdec) (hw _ hpp)
    | 12, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 (rCut ii rb rx ry) 12 (g 57) (8 * 1)
      rw [e57]
      exact s_born hpre (by rdec) (by rdec) (by rdec) (by omega)
    | r + 13, hbr => cases hbr
  · simp only [rCut_born, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    rcases (show r = 5 ∧ r2 = 6 ∨ r = 5 ∧ r2 = 12 ∨ r = 6 ∧ r2 = 12 by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    · show Apart (g 26) (8 * 1) (g 30) (8 * 4)
      rw [hpv.2, e30, e22, cur_addr, cur_addr]
      exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (by omega)
    · show Apart (g 26) (8 * 1) (g 57) (8 * 1)
      rw [hpv.2, e22, e57, cur_addr]
      exact vs_apart hpre (by omega) (by omega) (by decide) (by decide)
    · show Apart (g 30) (8 * 4) (g 57) (8 * 1)
      rw [e30, e22, e57, cur_addr]
      exact vs_apart hpre (by omega) (by omega) (by decide) (by decide)

/-- **The store cut's aliases** (`r1` to `r4`), from its facts. -/
theorem rCut_al (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ii : Nat} {rb rx ry : Reg64}
    {g : Nat → BitVec 64} {d : MachineData} {ℓ pp i t j : Nat} {A cur B : List Nat}
    (hP : PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t j g d)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (hk : Keeps σ S m0 d.dmem)
    (e57 : (add64 (.var 54) (mul8 (.var 32))).eval ((rCut ii rb rx ry).envAt k g d) = g 57) :
    ∀ q ∈ (rCut ii rb rx ry).aliases, q.1.eval ((rCut ii rb rx ry).envAt k g d) =
      ((rCut ii rb rx ry).envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨hlf, -, hpv, e28, e43, -, e30, -, -, -, ht, -, -, hi4, -, -, -, e36, e37, e38, e39, e40,
    -⟩ := hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  set E' := (rCut ii rb rx ry).envAt k g d
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have h43' : E'.vars 43 = sp := (Coarsen.envAt_vars _ _ _ _ 43).trans e43
  have hvc' : UsizesAt d.dmem (g 22) cur := by
    rw [hlf.2.1.1]; exact (UsizesAt.split (UsizesAt.split hlf.2.1.2.2.1).1).2
  have hr6' : E'.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * i), 32) := by rw [← e30]; rfl
  intro q hq
  change q ∈ clos2 ++ pvAl ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := rCut ii rb rx ry) rfl e17 hlf.1 hk q hq
    · exact pvAl_al (B := rCut ii rb rx ry) rfl q hq
  simp only [szAlR, dAl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact al_var (B' := rCut ii rb rx ry) (r := 6) 32 rfl
  · rw [base_of (B := rCut ii rb rx ry) (r := 7) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 6 0 8) h43' (load_cur (j := 0) hr6' hvc' (by omega))).trans e36.symm
  · rw [base_of (B := rCut ii rb rx ry) (r := 8) (j := 37) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 6 (8 * 1) 8) h43' (load_cur (j := 1) hr6' hvc' (by omega))).trans
      e37.symm
  · rw [base_of (B := rCut ii rb rx ry) (r := 9) (j := 38) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 6 (8 * 2) 8) h43' (load_cur (j := 2) hr6' hvc' (by omega))).trans
      e38.symm
  · rw [base_of (B := rCut ii rb rx ry) (r := 10) (j := 39) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .load 6 (8 * 3) 8) h43' (load_cur (j := 3) hr6' hvc' (by omega))).trans
      e39.symm
  · rw [base_of (B := rCut ii rb rx ry) (r := 11) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .var 28) h43' e28).trans e40.symm
  · rw [base_of (B := rCut ii rb rx ry) (r := 12) (j := 57) (n := 8) rfl, z0, BitVec.add_zero]
    exact e57

/-- **The equal partition's unrolled loop's first side**: `!is_less(cur[pp], cur[i])`, its slot
(`r1`). -/
theorem e1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) e1
      (Pq rt σ S m0 e1 (PA1W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) r1
        (Pq rt σ S m0 r1 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 1)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, -, ht, hparts⟩, e33, hi4⟩,
    e35, e36, e37, e38, e39, e40⟩ := _root_.id hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_e1
  set E := e1.envAt k g st.data with hE
  set q := qE sizes cur pp
  set x := cur.getD i 0
  have hwx := cur_word hpre hperm (getD_mem (show i < cur.length by omega))
  have hwp := cur_word hpre hperm (getD_mem hpv.1)
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD x 0) :=
    load_size' hpre (show E.regions[7]? = some (szA sp x, 8) by rw [← e36]; rfl) hkeep hwx.1
  have L11 : E.load 11 0 8 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
    load_size' hpre (show E.regions[11]? = some (szA sp (cur.getD pp 0), 8) by rw [← e40]; rfl)
      hkeep hwp.1
  have hbit : (leN1 (.load 7 0 8) (.load 11 0 8) (.var 28) (.var 35)).eval E = Sort4.bitv (q x) := by
    rw [eval_leN1, show (Sym.load 7 0 8).eval E = E.load 7 0 8 from rfl,
      show (Sym.load 11 0 8).eval E = E.load 11 0 8 from rfl, L7, L11,
      show (Sym.var 35).eval E = g 35 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e35, e28]
    exact le_key hpre hwx.2 hwp.2
  have hlr := List.length_eq_length_filter_add (l := cur.take i) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk' := keeps_leaf hpre hS hA frameCut_e1 hreg.bornVS hm (ww_of_edgeOkF okE1R1).1
  have e17' := e17_edge hA okE1R1
  set g' := gOf σE1R1 E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44] → g' j = g j :=
    fix_of (by decide)
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  have g3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have g31 : (Sym.var 31).eval E = g 31 := rfl
  have lit8 : (Sym.lit 18446744073709551608).eval E = BitVec.ofNat 64 18446744073709551608 := rfl
  have e56' : g' 56 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
    (gOf_sv (σ' := σE1R1) (j := 56) (s := .load 11 0 8) rfl).trans L11
  have e55' : g' 55 = Sort4.bitv (q x) :=
    (gOf_sv (σ' := σE1R1) (j := 55) (s := leN1 (.load 7 0 8) (.load 11 0 8) (.var 28) (.var 35))
      rfl).trans hbit
  have e54' : g' 54 = if q x then reg m0 .rdx else
      reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (i + 1))) := by
    rw [hg', gOf_sv (σ' := σE1R1) (j := 54) (s := Sym.ite (lessOf (leN1 (.load 7 0 8) (.load 11 0 8)
      (.var 28) (.var 35))) (.var 3) (add64 (.var 31) (.lit 18446744073709551608))) rfl,
      ev_ite, eval_lessOf hbit, ev_add, g3, g31, lit8, e31,
      show cur.length - i = cur.length - (i + 1) + 1 by omega, sub8']
  have e57' : g' 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length (cur.take i) x) := by
    rw [hg', gOf_sv (σ' := σE1R1) (j := 57) (s := add64 (Sym.ite (lessOf (leN1 (.load 7 0 8)
      (.load 11 0 8) (.var 28) (.var 35))) (.var 3) (add64 (.var 31) (.lit 18446744073709551608)))
      (.bin .mul .W64 (.var 32) (.lit 8))) rfl]
    rw [ev_add, ev_ite, eval_lessOf hbit, ev_add,
      ev_mulLit (a := .var 32) (show (Sym.var 32).eval E = _ from e32), g3, g31, lit8, slot]
    by_cases hq : q x
    · simp only [hq, ↓reduceIte]; rw [Nat.mul_comm]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [e31, show cur.length - i = cur.length - (i + 1) + 1 by omega, sub8', addr_add]
      congr 2
      omega
  have hP' : PQW q L ℓ m0 sizes xs A cur B e c sp pp i t 1 g' st'.data := by
    have hfr : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
      frame_kept hpre hS hA frameCut_e1 hm wrE1 (a := a) ha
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
  obtain ⟨hlf', -, hpv', -, -, -, e30', -, -, -, -, -, -, -, -, -, -, e36', e37', e38', e39',
    e40', -⟩ := _root_.id hP'
  obtain ⟨hreg', hba'⟩ := rCut_regs (ii := 407) (rb := .r12) (rx := .r9) (ry := .rbp) hpre hperm
    hlf'.1 e17' hlf'.2.1.1 hpv' e30' (by omega) (by rcases ht with h | ⟨-, h⟩ <;> omega) e36' e37'
    e38' e39' e40' e57' hslot
  refine .done _ (.inl ⟨g', next_at (B := r1) hpre hS hA frameCut_e1 frameCut_rCut (by decide) hm hpc
    okE1R1 hreg' hba' (rCut_al hpre hP' e17' hk' ?_) (fun q hq => by cases hq) hP'⟩)
  rw [show gOf σE1R1 (e1.envAt k g st.data) 57 = _ from e57']
  show (add64 (.var 54) (mul8 (.var 32))).eval (r1.envAt k g' st'.data) = _
  rw [ev_add, ev_mul8, ev_gvar (c := r1) (g := g') (d := st'.data) 54,
    ev_gvar (c := r1) (g := g') (d := st'.data) 32, e54', f 32 (by decide), e32, ofNat_mul8', slot]
  by_cases hq : q x
  · simp only [hq, ↓reduceIte]
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    rw [addr_add]
    congr 2
    omega

/-- The bounds check of a store's next word: `cur[i + j]` an index of `sizes`. -/
theorem r_bound (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {iA : Nat} {ℓ pp i t j : Nat}
    {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) (rCut iA .r12 .r9 .rbp)
      (Pq rt σ S m0 (rCut iA .r12 .r9 .rbp) (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp
        i t j)) g st (rtRel σ.own))
    (hj : j < 4) :
    ((Sym.load 6 (8 * j) 8).eval ((rCut iA .r12 .r9 .rbp).envAt k g st.data)).toNat <
      ((Sym.var 44).eval ((rCut iA .r12 .r9 .rbp).envAt k g st.data)).toNat := by
  show (((rCut iA .r12 .r9 .rbp).envAt k g st.data).load 6 (8 * j) 8).toNat < (g 44).toNat
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨hlf, -, hpv, -, -, e44, e30, -, -, -, ht, -, -, hi4, -⟩ := hP
  obtain ⟨-, ⟨e22, -, hv, hperm, -⟩, -⟩ := hlf
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hw := cur_word hpre hperm (getD_mem (show i + j < cur.length by omega))
  rw [load_cur (show ((rCut iA .r12 .r9 .rbp).envAt k g st.data).regions[6]? =
    some (g 22 + BitVec.ofNat 64 (8 * i), 32) by rw [← e30]; rfl) hvc (by omega), e44,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
  exact hw.1

/-- **A store of the equal partition's unrolled loop and the next word's side** (`r1` to `r3`): the
word `i + j - 1` at its slot, the parts after it; the word `i + j`, its side and its slot. -/
theorem r_next (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {iA iB : Nat} {rb rx ry : Reg64} {ℓ pp i t j : Nat} {A cur B : List Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} {σ' : List (Nat × Sym)} {p r o cc : Nat} {bse : Sym}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) (rCut iA .r12 .r9 .rbp)
      (Pq rt σ S m0 (rCut iA .r12 .r9 .rbp) (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp
        i t j)) g st (rtRel σ.own))
    (hj : j < 4)
    (hm : Match ((rCut iA .r12 .r9 .rbp).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (rCut iB rb rx ry).i))
    (hok : edgeOkF 18 σ' (rCut iA .r12 .r9 .rbp) (rCut iB rb rx ry) p Sy
      (writable (rCut iA .r12 .r9 .rbp)) = true)
    (hww : writesWithin Sy [(0, 0, 128), (12, 0, 8)] = true) (hW : WritesW Sy 12 0 (.var 35))
    (hr : r = 7 + j) (ho : o = 8 * j)
    (h35 : sv σ' 35 = .load 6 o 8)
    (h55 : sv σ' 55 = leN (.load r 0 8) (.var 56) (.var 28) (.load 6 o 8))
    (h54 : sv σ' 54 = .ite (lessOf (leN (.load r 0 8) (.var 56) (.var 28) (.load 6 o 8))) (.var 3) bse)
    (h32 : sv σ' 32 = cnt32)
    (h57 : sv σ' 57 =
      add64 (.ite (lessOf (leN (.load r 0 8) (.var 56) (.var 28) (.load 6 o 8))) (.var 3) bse)
        (mul8 cnt32))
    (hfix : (lfJ ++ [28, 30, 33, 34, 36, 37, 38, 39, 40, 43, 44, 56]).all
      (fun j => decide (sv σ' j = Sym.var j)) = true)
    (hcc : BitVec.ofNat 64 (8 * (j + 1)) + BitVec.ofNat 64 cc = 0#64)
    (hbse : bse.eval ((rCut iA .r12 .r9 .rbp).envAt k g st.data) = g 31 + BitVec.ofNat 64 cc)
    (h31 : ∀ y, 4 ≤ y → g 31 = reg m0 .rdx + BitVec.ofNat 64 (8 * y) →
      gOf σ' ((rCut iA .r12 .r9 .rbp).envAt k g st.data) 31 =
        reg m0 .rdx + BitVec.ofNat 64 (8 * (y - if j + 1 = 4 then 4 else 0))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) (rCut iB rb rx ry)
      (Pq rt σ S m0 (rCut iB rb rx ry) (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t
        (j + 1)))
      (gOf σ' ((rCut iA .r12 .r9 .rbp).envAt k g st.data)) st' (rtRel σ.own) := by
  subst hr ho
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, ht, hparts, e33, hi4, hj1, -, e35, e36,
    e37, e38, e39, e40, e56, e55, e57⟩ := hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_rCut
  set E := (rCut iA .r12 .r9 .rbp).envAt k g st.data with hE
  set q := qE sizes cur pp
  set w := i + j - 1
  set x := cur.getD w 0
  set x' := cur.getD (i + j) 0
  have hw1 : w + 1 = i + j := by omega
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hr6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * i), 32) := by rw [← e30]; rfl
  have hwx := cur_word hpre hperm (getD_mem (show w < cur.length by omega))
  have hwx' := cur_word hpre hperm (getD_mem (show i + j < cur.length by omega))
  have hwp := cur_word hpre hperm (getD_mem hpv.1)
  have hrr : E.regions[7 + j]? = some (szA sp x', 8) := by
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · rw [← e37]; rfl
    · rw [← e38]; rfl
    · rw [← e39]; rfl
  have Lx : E.load 6 (8 * j) 8 = BitVec.ofNat 64 x' := load_cur hr6 hvc (by omega)
  have Ls : E.load (7 + j) 0 8 = BitVec.ofNat 64 (sizes.getD x' 0) := load_size' hpre hrr hkeep hwx'.1
  have hbit : (leN (.load (7 + j) 0 8) (.var 56) (.var 28) (.load 6 (8 * j) 8)).eval E =
      Sort4.bitv (q x') := by
    rw [eval_leN, show (Sym.load (7 + j) 0 8).eval E = E.load (7 + j) 0 8 from rfl,
      show (Sym.load 6 (8 * j) 8).eval E = E.load 6 (8 * j) 8 from rfl, Ls, Lx,
      show (Sym.var 56).eval E = g 56 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e56, e28]
    exact le_key hpre hwx'.2 hwp.2
  have hlr := List.length_eq_length_filter_add (l := cur.take (i + j)) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr
  have htake : cur.take (i + j) = cur.take w ++ [x] := by
    rw [← hw1]; exact take_succ_getD (by omega)
  -- the edge's ghosts
  have hk' := keeps_leaf hpre hS hA frameCut_rCut hreg.bornVS hm (ww_of_edgeOkF hok).1
  have e17' := e17_edge hA hok
  set g' := gOf σ' E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 30, 33, 34, 36, 37, 38, 39, 40, 43, 44, 56] → g' j = g j :=
    fix_of hfix
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  have g3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have e35' : g' 35 = BitVec.ofNat 64 x' := (gOf_sv h35).trans Lx
  have e55' : g' 55 = Sort4.bitv (q x') := (gOf_sv h55).trans hbit
  have e32' : g' 32 = BitVec.ofNat 64 ((cur.take (i + j)).filter q).length := by
    rw [hg', gOf_sv h32, cnt32, ev_add, ev_zext8 (E := E) (a := .var 55) (c := q x) e55,
      show (Sym.var 32).eval E = g 32 from rfl, e32, cnt_succ, htake]
  simp only [show j ≠ 4 by omega, ↓reduceIte, Nat.sub_zero] at e31
  have e54' : (Sym.ite (lessOf (leN (.load (7 + j) 0 8) (.var 56) (.var 28) (.load 6 (8 * j) 8)))
      (.var 3) bse).eval E =
        if q x' then reg m0 .rdx else reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (i + j + 1))) := by
    rw [ev_ite, eval_lessOf hbit, g3, hbse, e31,
      show cur.length - i = cur.length - (i + j + 1) + (j + 1) by omega, subK _ _ _ _ hcc]
  have e57' : g' 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length (cur.take (i + j)) x') := by
    rw [hg', gOf_sv h57, ev_add, ev_mul8, e54', ← gOf_sv h32 (E := E), ← hg', e32', ofNat_mul8', slot]
    by_cases hq : q x'
    · simp only [hq, ↓reduceIte]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [addr_add]
      congr 2
      omega
  -- the store
  have hlr0 := List.length_eq_length_filter_add (l := cur.take w) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr0
  have hslot0 : slot q cur.length (cur.take w) x < cur.length := by
    unfold slot; split <;> omega
  have hslot : slot q cur.length (cur.take (i + j)) x' < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlfs, hparts'⟩ := q_store hpre hS hA frameCut_rCut hm hww hW hlf hparts
    (by simp only [List.length_take]; omega) hslot0 (show E.regions[12]? = some (_, 8) by rw [← e57]; rfl)
    e35 hwx.2
  rw [← htake] at hparts'
  have hlf' := hlfs.ghosts fl
  have hP' : PQW q L ℓ m0 sizes xs A cur B e c sp pp i t (j + 1) g' st'.data := by
    unfold PQW
    rw [show i + (j + 1) - 1 = i + j by omega]
    refine ⟨hlf', hℓ0, hpv.ghosts fl, ?_, ?_, ?_, ?_, h31 _ (by omega) e31, e32', ?_, ht, hparts', ?_, hi4,
      by omega, by omega, e35', ?_, ?_, ?_, ?_, ?_, ?_, e55', e57'⟩ <;> rw [f _ (by decide)]
    exacts [e28, e43, e44, by rw [f 22 (by decide)]; exact e30, e34, by rw [f 22 (by decide)]; exact e33,
      e36, e37, e38, e39, e40, e56]
  obtain ⟨-, -, hpv', -, -, -, e30', -, -, -, -, -, -, -, -, -, -, e36', e37', e38', e39', e40', -⟩ :=
    _root_.id hP'
  obtain ⟨hreg', hba'⟩ := rCut_regs (ii := iB) (rb := rb) (rx := rx) (ry := ry) hpre hperm hlf'.1 e17'
    hlf'.2.1.1 hpv' e30' (by omega) (by rcases ht with h | ⟨-, h⟩ <;> omega) e36' e37' e38' e39' e40'
    e57' hslot
  refine next_at hpre hS hA frameCut_rCut frameCut_rCut (List.mem_singleton_self _) hm hpc hok hreg' hba'
    (rCut_al hpre hP' e17' hk' ?_) (fun q hq => by cases hq) hP'
  rw [ev_add, ev_mul8, ev_gvar (c := rCut iB rb rx ry) (g := g') (d := st'.data) 54,
    ev_gvar (c := rCut iB rb rx ry) (g := g') (d := st'.data) 32, hg', gOf_sv h54, gOf_sv h32,
    gOf_sv h57, ev_add, ev_mul8]

/-! ## The instances -/

/-- **The equal partition's first store** and its second word's side (`r2`). -/
theorem r1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) r1
      (Pq rt σ S m0 r1 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 1)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) r2
        (Pq rt σ S m0 r2 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 2)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_false hc.1 (r_bound (iA := 407) (j := 1) hpre hA (by decide))).elim
  refine .done _ (.inl ⟨_, r_next (r := 8) (o := 8) (cc := 18446744073709551600)
    (bse := add64 (.var 31) (.lit 18446744073709551600)) hS hpre hA (by decide) hm hpc okR1R2
    wrR1.2.1 wrR1.2.2 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · rw [ev_add]; rfl
  · intro y _ h
    rw [gOf_sv (s := .var 31) rfl]
    exact h

/-- **The equal partition's second store** and its third word's side (`r3`). -/
theorem r2_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) r2
      (Pq rt σ S m0 r2 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 2)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) r3
        (Pq rt σ S m0 r3 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 3)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_false hc.1 (r_bound (iA := 423) (j := 2) hpre hA (by decide))).elim
  refine .done _ (.inl ⟨_, r_next (r := 9) (o := 16) (cc := 18446744073709551592)
    (bse := add64 (.var 31) (.lit 18446744073709551592)) hS hpre hA (by decide) hm hpc okR2R3
    wrR2.2.1 wrR2.2.2 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · rw [ev_add]; rfl
  · intro y _ h
    rw [gOf_sv (s := .var 31) rfl]
    exact h

/-- **The equal partition's third store** and its fourth word's side (`r4`), RCX four words
lower. -/
theorem r3_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) r3
      (Pq rt σ S m0 r3 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 3)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) r4
        (Pq rt σ S m0 r4 (PQW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t 4)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR3 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (panic_false hc.1 (r_bound (iA := 439) (j := 3) hpre hA (by decide))).elim
  refine .done _ (.inl ⟨_, r_next (r := 10) (o := 24) (cc := 18446744073709551584)
    (bse := add64 (.lit 18446744073709551584) (.var 31)) hS hpre hA (by decide) hm hpc okR3R4
    wrR3.2.1 wrR3.2.2 rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · rw [ev_add, BitVec.add_comm]; rfl
  · intro y hy h
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 4 := ⟨y - 4, by omega⟩
    rw [gOf_sv (s := add64 (.lit 18446744073709551584) (.var 31)) rfl, ev_add,
      show (if 3 + 1 = 4 then 4 else 0) = 4 from rfl]
    show BitVec.ofNat 64 18446744073709551584 + g 31 = _
    rw [h, BitVec.add_comm, subK _ _ _ _ (by decide), Nat.add_sub_cancel]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
