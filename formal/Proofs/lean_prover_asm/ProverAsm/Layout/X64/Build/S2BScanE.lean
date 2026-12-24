module

public import ProverAsm.Layout.X64.Build.S2BScanP

/-!
# `split_stack` (S2), its placements' scan: the heads after the first stacked placement

At `cB k` (`XB`) the pairs are the placed columns among the first `k`, in a block. Placement `k` `None` goes on to
`cB (k + 1)`; `Some` with room in the block, to the push `cP (k + 1)` (`XP`); `Some` with the block full, through
`do_reserve_and_handle` to `cRv (k + 1)` (`cB_reserve`); past the last, to the sort (`cSort`, two pairs or more:
`XSort`) or to the join (`c907b`, one pair).

- `twoC_eval`: the test of two pairs or more;
- `XSort`, `cB_step`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Model.Witness.Columns (placedCols)
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **At the sort** (`cSort`): the pairs all the placed columns in column order, two or more, in a block. -/
def XSort (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ (g 168).toNat = (placedCols a.layout.placements).length ∧
    (placedCols a.layout.placements).length ≤ (g 167).toNat ∧ 2 ≤ (placedCols a.layout.placements).length ∧
    PairsB σs T sc m0 a (placedCols a.layout.placements) g σ d

/-- The test of two pairs or more. -/
theorem twoC_eval {env : Env} : twoC.eval env = !decide ((env.vars 168).toNat < 2) := by
  simp [twoC, SBool.eval, Sym.eval, CmpOp.apply, BitVec.ult]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

omit [Host] in
theorem cSort_rs : cSort.rs = rsB [] := rfl
omit [Host] in
theorem cSort_bounds : cSort.bounds = boundsD ++ [] := rfl
omit [Host] in
theorem cSort_aliases : cSort.aliases = aliasD ++ [] := rfl

/-- **The scan's head after the first stacked placement** (`cB n`): placement `n` `None`, to `cB (n + 1)`; past the
last, to the sort or the join. -/
theorem cB_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {n : Nat}
    (hw : walkOkBG (cB n) (tgtB n) (fB n) = true) (hwR : walkB (cB n) fBR = true) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cB n) (XB σs T sc m0 a n) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cB (n + 1)) (XB σs T sc m0 a (n + 1)) g st2) ∨
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cP (n + 1)) (XP σs T sc m0 a (n + 1)) g st2) ∨
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cRv (n + 1)) (XRv σs T sc m0 a (n + 1)) g st2) ∨
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R cSort (XSort σs T sc m0 a) g st2) ∨
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R c907b (X907 σs T sc m0 a) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hb : ∀ σ, XB σs T sc m0 a n g σ st.data → BlksB σs T sc m0 ((cB n).envAt k g st.data) [] g σ st.data :=
    fun σ hx => X829.blks hx.1
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := rsP) (dx := []) h hS8 hA (cB_rs n) (cB_dirty n) hb
  have hpl : PlAt a m0 (((cB n).envAt k g st.data).base (rD + 2)) a.layout.placements
      ((cB n).envAt k g st.data).mem0 := by
    show PlAt a m0 (g 171) a.layout.placements st.data.dmem
    rw [hx0.2.1]
    exact hpl0
  have hlen := h.nPlacements
  -- the walk keeps the pairs
  have hkeep : ∀ (σ : RtState) (S' : SState) (st1 : MachineState), XB σs T sc m0 a n g σ st.data →
      Match ((cB n).envAt k g st.data) S' st1.data → writesWithin S' (limS2 (cB n)) = true →
      ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g 166)
        ((pairsUpTo a.layout.placements n).map tri) := fun σ S' st1 hx hm hw =>
    pairsB_walk h hS8 hA (cB_rs n) (cB_dirty n) hB.2.2.2.1 hx.1 hx.2.2.2.2.2.2 hx.2.2.2.2.1
      (fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil) hm hw
  refine walkStepB hp hA (walkOkBG_and hw hwR) fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  obtain ⟨hf, hfR⟩ := Bool.and_eq_true _ _ |>.mp hf
  unfold fB at hf
  simp only [Bool.or_eq_true] at hf
  rcases hf with ((((hs | hN) | hP) | hR) | hSo) | hJ
  · rcases leafOkB_cases hl with ⟨i, hs', hi, hrsp⟩ | ⟨i, e, hs', hi, -⟩ | ⟨l, e, hs', -⟩
    · rw [hs'] at hpc
      exact (stop_leaf hp hA (by rfl) hm hrsp (List.contains_iff_mem.mp hi) hpc).mono fun _ h =>
        .inr (.inr (.inr (.inr (.inr h))))
    · unfold stopLf at hs
      rw [hs'] at hs
      simp only at hs
      rw [hs] at hi
      cases hi
    · unfold stopLf at hs
      rcases hs' with hs' | hs' <;> rw [hs'] at hs <;> cases hs
  · -- placement `n` `None`
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
    obtain ⟨⟨hn, hE⟩, hC⟩ := hN
    unfold edgeTo atI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
    have hnone : a.layout.placements.getD n none = none := by
      have ht := tag_eval (by rw [hlen]; exact hn) hpl
      rw [cond_of hc hC] at ht
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hn)]
      exact (Option.isNone_iff_eq_none.mp ht.symm)
    rcases leafOkB_cases hl with ⟨i, hs', hi, -⟩ | ⟨i, e, hs', hi, he, hok, hcov⟩ | ⟨l, e, hs', -⟩
    · rw [hs] at hs'
      cases hs'
      exact absurd hi (by decide)
    · rw [hs] at hs'
      cases hs'
      cases he
      rw [hs] at hpc
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB
      simp only [tgtB, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := cB (n + 1) }
      have hg' : gOf (σB e lf.S) ((cB n).envAt k g st.data) = g := σIs_nil hσ _
      have hpairs : pairsUpTo a.layout.placements (n + 1) = pairsUpTo a.layout.placements n := by
        rw [pairsUpTo_succ, hnone]
        simp
      exact .done _ (.inl ⟨_, edgeB (e := e) (X := XB σs T sc m0 a n) (X' := XB σs T sc m0 a (n + 1))
        (xs := rsP) (ys := rsP) (dx := []) (ax := []) (bx := []) h hS8 hRO (cB_rs n)
        (cB_dirty n) (cB_alookup n) (cB_dirtyIn n) (cB_rs (n + 1)) (cB_bounds (n + 1)) (cB_aliases (n + 1)) hA hb
        hm hpc (fun _ h => absurd h List.not_mem_nil) hok hcov (by rw [hpB]; exact fresh2_none (by rw [cB_rs]; decide))
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        (fun σ _ hx hkb _ hgp => by
          rw [hg']
          unfold XB
          rw [hpairs]
          obtain ⟨hx829, h171, -, h168, hle, hpos, hpb⟩ := hx
          exact ⟨hx829.keep hkb (fun _ h => h) hgp, h171, by omega, h168, hle, hpos,
            hpb.1.keep hkb (fun _ h => h) hgp, hkeep σ lf.S st1 ⟨hx829, h171, by omega, h168, hle, hpos, hpb⟩ hm
              (writes_of_edgeOk2' hok), hpb.2.2⟩)⟩)
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
  · -- placement `n` `Some`, room in the pairs' block: the push
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨⟨hn, hE⟩, hC⟩ := hP
    obtain ⟨hCl, hCt⟩ := hasC_two hC
    unfold edgeTo atI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
    obtain ⟨hx829, h171, -, h168, hle, -, hpb⟩ := hx0
    set len := (pairsUpTo a.layout.placements n).length
    have hne : g 168 ≠ g 167 := by
      have := cond_of hc hCl
      rw [lenC_eval] at this
      simpa using this
    have hlt : len < (g 167).toNat := by
      refine Nat.lt_of_le_of_ne hle fun he => hne (BitVec.eq_of_toNat_eq ?_)
      rw [h168, he]
    have hcap := hpb.2.2.1
    have ht := tag_eval (by rw [hlen]; exact hn) hpl
    rw [cond_of hc hCt] at ht
    obtain ⟨p, hpn⟩ : ∃ p, a.layout.placements[n]'(by rw [hlen]; exact hn) = some p := by
      cases hq : a.layout.placements[n]'(by rw [hlen]; exact hn) with
      | none => rw [hq] at ht; cases ht
      | some p => exact ⟨p, rfl⟩
    have hw169 := plWord_eval (by rw [hlen]; exact hn) hpl hpn
    have hpn' : a.layout.placements.getD n none = some p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hn), hpn]
      rfl
    have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
    have hblk := hpb.1.1 _ hmem (by omega)
    rcases leafOkB_cases hl with ⟨i, hs', hi, -⟩ | ⟨i, e, hs', hi, he, hok, hcov⟩ | ⟨l, e, hs', -⟩
    · rw [hs] at hs'
      cases hs'
      exact absurd hi (by decide)
    · rw [hs] at hs'
      cases hs'
      cases he
      rw [hs] at hpc
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB
      simp only [tgtB, Option.map_some, Option.getD_some] at hσ hpB
      set env := (cB n).envAt k g st.data
      have hgv := σIs_gOf hσ env
      refine .done _ (.inr (.inl ⟨_, push_edge h hS8 hRO (cB_rs n) (cB_dirty n) rfl (cB_alookup n) (cB_dirtyIn n) hA
        (by omega) (by omega) (fun σ hx => ⟨hx.1, hx.2.1, by simpa using hx.2.2.2.1, by simpa using hlt,
          by simpa using hx.2.2.2.2.2.2⟩) (by simpa using hpn') hm hpc hok hcov hpB
        (fun j h1 h2 h3 => by
          rw [hgv]
          simp only [plW, List.lookup, show (j == 172) = false from beq_false_of_ne h3,
            show (j == 169) = false from beq_false_of_ne h1, show (j == 170) = false from beq_false_of_ne h2,
            Option.getD_none]
          rfl)
        (by rw [hgv]; exact hw169.1) (by rw [hgv]; exact hw169.2)
        (by rw [hgv]; simp only [Nat.add_sub_cancel]; exact pairSlot_eval h168)⟩))
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
  · -- placement `n` `Some`, the pairs' block full: `do_reserve_and_handle`
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
    obtain ⟨⟨⟨⟨⟨⟨⟨hn, hE⟩, hC⟩, hrdi⟩, hrsi⟩, hrdx⟩, hrcx⟩, hr8⟩ := hR
    obtain ⟨hCl, hCt⟩ := hasC_two hC
    unfold callTo callI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨⟨hs, hrsp⟩, hσ⟩, hpB⟩ := hE
    rcases leafOkB_cases hl with ⟨i, hs', -⟩ | ⟨i, e, hs', -⟩ | ⟨l, e, hs', he, hle, hok, hcov⟩
    · rw [hs] at hs'
      cases hs'
    · rw [hs] at hs'
      cases hs'
    · have hl' : l = coreReserveSym := by
        rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
        rfl
      subst hl'
      rw [show (cB n).ret = 883 from rfl] at he
      have he' : e = eR (n + 1) := by
        simp only [tgtB, Option.some.injEq] at he
        exact he.symm
      subst he'
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB
      simp only at hσ hpB
      rw [show tgtB n 883 = some (eR (n + 1)) from rfl] at hσ hpB
      simp only [Option.map_some, Option.getD_some] at hσ hpB
      rw [hs] at hpc
      unfold fBR at hfR
      rw [hs] at hfR
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hfR
      exact (cB_reserve h hS8 hSr hres hRO hn hA hm hc hpc (by simpa using hrsp) hCl hCt hrdi hrsi hrdx hrcx hr8 hσ
        hpB hok hcov hfR.1 hfR.2).mono fun _ h2 => h2.elim (fun h2 => .inr (.inr (.inl h2))) fun h2 =>
          .inr (.inr (.inr (.inr (.inr h2))))
  · -- past the last placement, two pairs or more: the sort
    simp only [Bool.and_eq_true, beq_iff_eq] at hSo
    obtain ⟨⟨rfl, hE⟩, hC⟩ := hSo
    unfold edgeTo atI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
    have h2 : ¬ (g 168).toNat < 2 := by
      have := cond_of hc hC
      rw [twoC_eval] at this
      simpa using this
    rcases leafOkB_cases hl with ⟨i, hs', hi, -⟩ | ⟨i, e, hs', hi, he, hok, hcov⟩ | ⟨l, e, hs', -⟩
    · rw [hs] at hs'
      cases hs'
      exact absurd hi (by decide)
    · rw [hs] at hs'
      cases hs'
      cases he
      rw [hs] at hpc
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB
      simp only [tgtB, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := cSort }
      have hg' : gOf (σB e lf.S) ((cB 210).envAt k g st.data) = g := σIs_nil hσ _
      have hpairs : pairsUpTo a.layout.placements 210 = placedCols a.layout.placements := by
        rw [← hlen]
        exact pairsUpTo_length _
      exact .done _ (.inr (.inr (.inr (.inl ⟨_, edgeB (e := e) (X := XB σs T sc m0 a 210) (X' := XSort σs T sc m0 a)
        (xs := rsP) (ys := []) (dx := []) (ax := []) (bx := []) h hS8 hRO (cB_rs 210)
        (cB_dirty 210) (cB_alookup 210) (cB_dirtyIn 210) cSort_rs cSort_bounds cSort_aliases hA hb
        hm hpc (fun _ h => absurd h List.not_mem_nil) hok hcov (by rw [hpB]; exact fresh2_none (by rw [cSort_rs]; decide))
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        (fun σ _ hx hkb _ hgp => by
          have hel := hkeep σ lf.S st1 hx hm (writes_of_edgeOk2' hok)
          rw [hg']
          obtain ⟨hx829, h171, -, h168, hle, hpos, hpb⟩ := hx
          rw [hpairs] at h168 hle hel
          unfold PairsB at hpb
          exact ⟨hx829.keep hkb (fun _ h => h) hgp, h171, h168, hle, by omega,
            hpb.1.keep hkb (fun _ h => h) hgp, hel, hpb.2.2⟩)⟩))))
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
  · -- past the last placement, one pair: the join
    simp only [Bool.and_eq_true, beq_iff_eq] at hJ
    obtain ⟨⟨rfl, hE⟩, hC⟩ := hJ
    unfold edgeTo atI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
    rcases leafOkB_cases hl with ⟨i, hs', hi, -⟩ | ⟨i, e, hs', hi, he, hok, hcov⟩ | ⟨l, e, hs', -⟩
    · rw [hs] at hs'
      cases hs'
      exact absurd hi (by decide)
    · rw [hs] at hs'
      cases hs'
      cases he
      rw [hs] at hpc
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB
      simp only [tgtB, Option.map_some, Option.getD_some] at hσ hpB
      set env := (cB 210).envAt k g st.data
      set g' := gOf (σB e907 lf.S) env with hg'
      have hgv := σIs_gOf hσ env
      have hlow : ∀ j, j ≠ 165 → g' j = g j := fun j hj => by
        rw [hg', hgv]
        simp only [List.lookup, show (j == 165) = false from beq_false_of_ne hj, Option.getD_none]
        rfl
      have h165 : g' 165 = addrOf ".LCPI325_1" := by rw [hg', hgv]; rfl
      have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
      have hpairs : pairsUpTo a.layout.placements 210 = placedCols a.layout.placements := by
        rw [← hlen]
        exact pairsUpTo_length _
      refine .done _ (.inr (.inr (.inr (.inr (.inl ⟨g', edgeB (e := e907) (X := XB σs T sc m0 a 210) (X' := X907 σs T sc m0 a)
        (xs := rsP) (ys := rsC) (dx := []) (ax := alC) (bx := []) h hS8 hRO (cB_rs 210)
        (cB_dirty 210) (cB_alookup 210) (cB_dirtyIn 210) c907b_rs c907b_bounds c907b_aliases hA hb hm hpc
        (fun q hq => by
          simp only [e907, List.mem_singleton] at hq
          rw [hq]
          decide) hok hcov ?_ ?_ (fun _ h => absurd h List.not_mem_nil) ?_⟩)))))
      · rw [hpB]
        obtain ⟨⟨⟨-, σ, ⟨hr, hx⟩, -⟩, -⟩, -⟩ := id hA.p
        obtain ⟨-, hkb, -, hgp⟩ := runB_walk h hS8 hRO hA (cB_rs 210) (cB_dirty 210) hB.2.2.2.1 hr (hb σ hx).1
          (hb σ hx).2 hm (writes_of_edgeOk2' hok)
        have hvb := (hb σ hx).1.keep hkb (fun _ h => h) hgp
        exact fresh2_lcpi1 h hS8 c907b_rs c907b_ro c907b_born ((hlow 17 (by omega)).trans (Fragment.base17 hA))
          ((hlow 56 (by omega)).trans hB.2.2.2.1) ((hlow 83 (by omega)).trans h83) h165 (hA.kept.trans hk1)
          ⟨fun _ => by rw [hlow 98 (by omega)]; exact hvb.1 rfl, fun _ => by rw [hlow 99 (by omega)]; exact hvb.2 rfl⟩
      · intro q hq
        simp only [alC, List.mem_singleton] at hq
        subst hq
        show addrOf ".LCPI325_1" = ((c907b.regions g')[rD + 2]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get, c907b_rs, show (rsB rsC)[rD + 2]? = some (165, 16) from rfl, Option.map_some,
          Option.map_some, Option.getD_some, h165]
        simp
      · intro σ _ hx hkb _ hgp
        have hel := hkeep σ lf.S st1 hx hm (writes_of_edgeOk2' hok)
        obtain ⟨hx829, h171, -, h168, hle, hpos, hpb⟩ := hx
        rw [hpairs] at h168 hle hel
        have h1 : (g 168).toNat < 2 := by
          have := cond_of hc hC
          rw [twoC_eval] at this
          have h' : (env.vars 168).toNat < 2 := by simpa using this
          exact h'
        unfold X907
        rw [placedOrder_short (by omega)]
        have he : ∀ j, j < 165 ∨ 165 < j → g' j = g j := fun j hj => hlow j (by omega)
        refine ⟨X829.congr (hx829.keep hkb (fun _ h => h) hgp) fun j hj => he j (by omega),
          (he 171 (by omega)).trans (h171.trans (he 40 (by omega)).symm), ?_, ?_, .inr ⟨?_, ?_, ?_⟩⟩
        · show (g' 168).toNat = _
          rw [he 168 (by omega)]
          exact h168
        · show _ ≤ (g' 167).toNat
          rw [he 167 (by omega)]
          exact hle
        · have hLU : LU a g' 27 = LU a g 27 := LU_congr_lt fun i hi => he i (by omega)
          show Blks σs T sc m0 (LU a g' 27 ++ [(g' 166, 24 * (g' 167).toNat)]) σ st1.data
          rw [hLU, he 166 (by omega), he 167 (by omega)]
          exact hpb.1.keep hkb (fun _ h => h) hgp
        · show ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g' 166) _
          rw [he 166 (by omega)]
          exact hel
        · show 24 * (g' 167).toNat < 2 ^ 63 ∧
            (g' 26 = 0 ∨ (g' 166, 24 * (g' 167).toNat) ≠ (g' 22, 8 * (g' 26).toNat))
          rw [he 167 (by omega), he 166 (by omega), he 22 (by omega), he 26 (by omega)]
          exact hpb.2.2
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

end

end

end ProverAsm.Layout.X64.Build
