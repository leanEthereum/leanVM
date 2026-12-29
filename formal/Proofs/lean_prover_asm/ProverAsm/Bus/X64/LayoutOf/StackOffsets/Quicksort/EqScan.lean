module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqStart

/-!
# `quicksort`'s equal partition: the bounds checks

`e0_step`: the unrolled loop's first word an index of `sizes`, to the four words' sizes (`e1`).
`f0_step`: the single-word loop's word an index of `sizes`, to its size (`f1`). As `a0_step` and
`b0_step`, with the scan's regions one higher (region 5 holds the pivot's word).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_e1 : FrameCut e1 := ⟨rfl, fun q hq => by simpa [e1, eCut] using hq⟩
theorem frameCut_f1 : FrameCut f1 := ⟨rfl, fun q hq => by simpa [f1, eCut] using hq⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`e1`'s regions**: the pivot's word, the scan's four words apart from it, their sizes' words
and the pivot's, read only. -/
theorem e1_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp : Nat} (hpv : Piv cur pp g)
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i + 4 ≤ cur.length)
    (hd : i + 4 ≤ pp ∨ pp < i)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e37 : g 37 = szA sp (cur.getD (i + 1) 0))
    (e38 : g 38 = szA sp (cur.getD (i + 2) 0)) (e39 : g 39 = szA sp (cur.getD (i + 3) 0))
    (e40 : g 40 = szA sp (cur.getD pp 0)) : RegsOk σ S m0 e1 g ∧ BornApart e1 g := by
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpp := hpv.1
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 e1 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 e1 6 (g 30) (8 * 4)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 4) (by decide) (by decide) (by decide) hi
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e37]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 9, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e38]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 10, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e39]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 11, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by decide) (by decide) (hw _ hpp)
    | r + 12, hbr => cases hbr
  · simp only [e1, eCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 26) (8 * 1) (g 30) (8 * 4)
    rw [hpv.2, e30, e22, cur_addr, cur_addr]
    exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (by omega)

/-- **`f1`'s regions**: the pivot's word, the scan's word apart from it, its size's word and the
pivot's, read only. -/
theorem f1_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp : Nat} (hpv : Piv cur pp g)
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i < cur.length) (hd : i ≠ pp)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e40 : g 40 = szA sp (cur.getD pp 0)) :
    RegsOk σ S m0 f1 g ∧ BornApart f1 g := by
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpp := hpv.1
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 f1 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 f1 6 (g 30) (8 * 1)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by decide) (by decide) (hw _ hi)
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by decide) (by decide) (hw _ hpp)
    | r + 9, hbr => cases hbr
  · simp only [f1, eCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 26) (8 * 1) (g 30) (8 * 1)
    rw [hpv.2, e30, e22, cur_addr, cur_addr]
    exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (by omega)

/-- **The equal partition's unrolled loop's first bounds check**: the word `cur[i]` an index of
`sizes`; the four words' sizes' addresses and the pivot's (`e1`). -/
theorem e0_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) e0
      (Pq rt σ S m0 e0 (PA0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) e1
        (Pq rt σ S m0 e1 (PA1W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨hlf, -, hpv, -, e43, e44, e30, -, -, -, -, ht, -⟩, -, hi4⟩ := _root_.id hP
  have hpp := hpv.1
  have htn : t ≤ cur.length := by rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  set E := e0.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hr6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * i), 32) := by rw [← e30]; rfl
  have Lj : ∀ j, j < 4 → E.load 6 (8 * j) 8 = BitVec.ofNat 64 (cur.getD (i + j) 0) :=
    fun j hj => load_cur hr6 hvc (by omega)
  have hw := cur_word hpre hperm (getD_mem (show i + 0 < cur.length by omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `cur[i]`'s bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (E.load 6 (8 * 0) 8).toNat < (g 44).toNat
    rw [Lj 0 (by decide), e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  · -- the four words' sizes (`e1`)
    have hk' := keeps_leaf hpre hS hA frameCut_e0 hreg.bornVS hm (ww_of_edgeOkF okE0E1).1
    have e17' := e17_edge hA okE0E1
    set g' := gOf σE0E1 E with hg'
    have f : ∀ j, j ∈ scanJ → g' j = g j := fix_of (by decide)
    have h43 : E.vars 43 = sp := e43
    have hsz : ∀ j, j < 4 → (Sym.load 6 (8 * j) 8).eval E = BitVec.ofNat 64 (cur.getD (i + j) 0) :=
      Lj
    have e28 : (Sym.var 28).eval E = BitVec.ofNat 64 (cur.getD pp 0) := hP.1.2.2.2.1
    have hP' : PA1W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g' st'.data :=
      ⟨⟨(hP.1.keep hpre fun a ha => frame_kept hpre hS hA frameCut_e0 hm wrE0 (a := a) ha).ghosts f,
        by rw [f 33 (by decide), f 22 (by decide)]; exact hP.2.1, hi4⟩,
        hsz 0 (by decide), ev_sizeAt h43 (hsz 0 (by decide)), ev_sizeAt h43 (hsz 1 (by decide)),
        ev_sizeAt h43 (hsz 2 (by decide)), ev_sizeAt h43 (hsz 3 (by decide)), ev_sizeAt h43 e28⟩
    obtain ⟨hreg', hba'⟩ := e1_regs hpre hperm hP'.1.1.1.1 e17' (by rw [f 22 (by decide)]; exact e22)
      (hpv.ghosts fun j hj => f j (List.mem_append_left _ hj)) hP'.1.1.2.2.2.2.2.2.1 (by omega)
      (by rcases ht with h | ⟨-, h⟩ <;> omega) hP'.2.2.1 hP'.2.2.2.1 hP'.2.2.2.2.1 hP'.2.2.2.2.2.1
      hP'.2.2.2.2.2.2
    refine .done _ (.inl ⟨g', next_at hpre hS hA frameCut_e0 frameCut_e1 (by decide) hm hpc okE0E1
      hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq) hP'⟩)
    set E' := e1.envAt k g' st'.data
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    have hvc' : UsizesAt st'.data.dmem (g' 22) cur := by
      rw [hP'.1.1.1.2.1.1]; exact (UsizesAt.split (UsizesAt.split hP'.1.1.1.2.1.2.2.1).1).2
    have hr6' : E'.regions[6]? = some (g' 22 + BitVec.ofNat 64 (8 * i), 32) := by
      rw [← hP'.1.1.2.2.2.2.2.2.1]; rfl
    have h43' : E'.vars 43 = sp := hP'.1.1.2.2.2.2.1
    change q ∈ clos2 ++ pvAl ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact clos2_al hpre (B := e1) rfl e17' hP'.1.1.1.1 hk' q hq
      · exact pvAl_al (B := e1) rfl q hq
    simp only [szAlE, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact al_var (B' := e1) (r := 6) 32 rfl
    · rw [base_of (B := e1) (r := 7) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 35) h43' hP'.2.1).trans hP'.2.2.1.symm
    · rw [base_of (B := e1) (r := 8) (j := 37) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .load 6 (8 * 1) 8) h43' (load_cur (j := 1) hr6' hvc' (by omega))).trans
        hP'.2.2.2.1.symm
    · rw [base_of (B := e1) (r := 9) (j := 38) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .load 6 (8 * 2) 8) h43' (load_cur (j := 2) hr6' hvc' (by omega))).trans
        hP'.2.2.2.2.1.symm
    · rw [base_of (B := e1) (r := 10) (j := 39) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .load 6 (8 * 3) 8) h43' (load_cur (j := 3) hr6' hvc' (by omega))).trans
        hP'.2.2.2.2.2.1.symm
    · rw [base_of (B := e1) (r := 11) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 28) h43' hP'.1.1.2.2.2.1).trans hP'.2.2.2.2.2.2.symm

/-- **The equal partition's single-word loop's bounds check**: the word `cur[i]` an index of
`sizes`; its size's address and the pivot's (`f1`). -/
theorem f0_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) f0
      (Pq rt σ S m0 f0 (PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) f1
        (Pq rt σ S m0 f1 (PB1W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨hlf, -, hpv, -, e43, e44, e30, -, -, -, -, ht, -⟩, -, hit⟩ := _root_.id hP
  have hpp := hpv.1
  have htn : t ≤ cur.length := by rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  set E := f0.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hr6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * i), 8) := by rw [← e30]; rfl
  have L0 : E.load 6 (8 * 0) 8 = BitVec.ofNat 64 (cur.getD (i + 0) 0) := load_cur hr6 hvc (by omega)
  have hw := cur_word hpre hperm (getD_mem (show i + 0 < cur.length by omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `cur[i]`'s bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (E.load 6 (8 * 0) 8).toNat < (g 44).toNat
    rw [L0, e44, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  · -- its size (`f1`)
    have hk' := keeps_leaf hpre hS hA frameCut_f0 hreg.bornVS hm (ww_of_edgeOkF okF0F1).1
    have e17' := e17_edge hA okF0F1
    set g' := gOf σF0F1 E with hg'
    have f : ∀ j, j ∈ scanJ → g' j = g j := fix_of (by decide)
    have h43 : E.vars 43 = sp := e43
    have e28 : (Sym.var 28).eval E = BitVec.ofNat 64 (cur.getD pp 0) := hP.1.2.2.2.1
    have hP' : PB1W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g' st'.data :=
      ⟨⟨(hP.1.keep hpre fun a ha => frame_kept hpre hS hA frameCut_f0 hm wrF0 (a := a) ha).ghosts f,
        by rw [f 33 (by decide), f 22 (by decide)]; exact hP.2.1, hit⟩,
        L0, ev_sizeAt h43 L0, ev_sizeAt h43 e28⟩
    obtain ⟨hreg', hba'⟩ := f1_regs hpre hperm hP'.1.1.1.1 e17' (by rw [f 22 (by decide)]; exact e22)
      (hpv.ghosts fun j hj => f j (List.mem_append_left _ hj)) hP'.1.1.2.2.2.2.2.2.1 (by omega)
      (by rcases ht with h | ⟨-, h⟩ <;> omega) hP'.2.2.1 hP'.2.2.2
    refine .done _ (.inl ⟨g', next_at hpre hS hA frameCut_f0 frameCut_f1 (by decide) hm hpc okF0F1
      hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq) hP'⟩)
    set E' := f1.envAt k g' st'.data
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    have h43' : E'.vars 43 = sp := hP'.1.1.2.2.2.2.1
    change q ∈ clos2 ++ pvAl ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact clos2_al hpre (B := f1) rfl e17' hP'.1.1.1.1 hk' q hq
      · exact pvAl_al (B := f1) rfl q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact al_var (B' := f1) (r := 6) 8 rfl
    · rw [base_of (B := f1) (r := 7) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 35) h43' hP'.2.1).trans hP'.2.2.1.symm
    · rw [base_of (B := f1) (r := 8) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
      exact (ev_sizeAt (x := .var 28) h43' hP'.1.1.2.2.2.1).trans hP'.2.2.2.symm

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
