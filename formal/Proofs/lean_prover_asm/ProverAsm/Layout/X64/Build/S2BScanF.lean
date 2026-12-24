module

public import ProverAsm.Layout.X64.Build.S2BScanE

/-!
# `split_stack` (S2), its placements' scan: the push

From `do_reserve_and_handle`'s return (`cRv n`) the scan goes on to the push (`cRv_step`); the push (`cP n`) writes
the pair `(n - 1, p)` in the next slot and goes on to `cB n` with one pair more (`cP_step`).

- `cRv_step`, `cP_step`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

theorem cRv_dirty (n : Nat) : (cRv n).dirty = dirtyS2 true true ++ [] := rfl
theorem cRv_dirtyIn (n : Nat) : dirtyIn (cRv n) = true :=
  (dirtyIn_eq (B := cRv 0) rfl rfl).trans (by decide +kernel)
theorem cRv_alookup (n : Nat) : (cRv n).aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
theorem cP_dirty (n : Nat) : (cP n).dirty = dirtyS2 true true ++ [(rD + 3, 0, 24)] := rfl
theorem cP_dirtyIn (n : Nat) : dirtyIn (cP n) = true :=
  (dirtyIn_eq (B := cP 0) rfl rfl).trans (by decide +kernel)
theorem cP_alookup (n : Nat) : (cP n).aliases.lookup inTaskS = some (4, 0) := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **From `do_reserve_and_handle`'s return** (`cRv n`): to the push `cP n`. -/
theorem cRv_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {n : Nat}
    (hw : walkOkBG (cRv n) (tgtRv n) (fRv n) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cRv n) (XRv σs T sc m0 a n) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cP n) (XP σs T sc m0 a n) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, -, -, -, -⟩ := id hA.p
  obtain ⟨-, -, hn0, hn, h168, -, -, ⟨p, hpn, h169, h170⟩⟩ := hx0
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  unfold fRv at hf
  rcases Bool.or_eq_true _ _ |>.mp hf with hs | hE
  · rcases leafOkB_cases hl with ⟨i, hs', hi, hrsp⟩ | ⟨i, e, hs', hi, -⟩ | ⟨l, e, hs', -⟩
    · rw [hs'] at hpc
      exact (stop_leaf hp hA (by rfl) hm hrsp (List.contains_iff_mem.mp hi) hpc).mono fun _ h => .inr h
    · unfold stopLf at hs
      rw [hs'] at hs
      simp only at hs
      rw [hs] at hi
      cases hi
    · unfold stopLf at hs
      rcases hs' with hs' | hs' <;> rw [hs'] at hs <;> cases hs
  · unfold edgeTo atI at hE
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
      simp only [tgtRv, Option.map_some, Option.getD_some] at hσ hpB
      set env := (cRv n).envAt k g st.data
      have hgv := σIs_gOf hσ env
      have hlow : ∀ j, j ≠ 172 → gOf (σB (eP n) lf.S) env j = g j := fun j h3 => by
        rw [hgv]
        simp only [List.lookup, show (j == 172) = false from beq_false_of_ne h3, Option.getD_none]
        rfl
      exact .done _ (.inl ⟨_, push_edge h hS8 hRO (cRv_rs n) (cRv_dirty n) rfl (cRv_alookup n) (cRv_dirtyIn n) hA
        hn0 hn (fun σ hx => ⟨hx.1, hx.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1⟩) hpn hm hpc hok hcov hpB
        (fun j _ _ h3 => hlow j h3) (by rw [hlow 169 (by decide)]; exact h169)
        (by rw [hlow 170 (by decide)]; exact h170) (by rw [hgv]; exact pairSlot_eval h168)⟩)
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

/-- What `cP n` asks of its blocks: the allocations' `Vec` buffers, and the slot inside the pairs' block. -/
theorem XP_blks {n : Nat} {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} (hx : XP σs T sc m0 a n g σ d) :
    BlksB σs T sc m0 ((cP n).envAt k g d) [(rD + 3, 0, 24)] g σ d := by
  obtain ⟨hx829, -, -, -, h168, hlt, hpb, -, h172⟩ := hx
  refine ⟨(X829.blks (env := (cP n).envAt k g d) hx829).1, fun q hq => ?_⟩
  have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
  have hb := hpb.1.1 _ hmem (by omega)
  refine ⟨_, hb, ?_⟩
  have hreg : ((cP n).envAt k g d).regions[rD + 3]? = some (g 172, 24) := by
    show ((cP n).regions g)[rD + 3]? = _
    rw [Cut.regions_get, cP_rs]
    rfl
  have hnw : NoWrap (g 172) 24 := by rw [h172]; exact noWrap_slot hb.1.1.2.2.2.1 (by omega)
  have := inRange_of_inLim hreg hnw (Nat.le_refl _) hq
  rw [h172] at this
  exact inRange_in (by omega) this

/-- **The push** (`cP n`): the pair `(n - 1, p)` written in the next slot, the length one more, on to `cB n`. -/
theorem cP_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {n : Nat}
    (hw : walkOkBG (cP n) (tgtP n) (fP n) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cP n) (XP σs T sc m0 a n) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cB n) (XB σs T sc m0 a n) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, -, -, -, -⟩ := id hA.p
  obtain ⟨-, -, hn0, hn, h168, hlt, hpb0, ⟨p, hpn, h169, h170⟩, h172⟩ := hx0
  have hb : ∀ σ, XP σs T sc m0 a n g σ st.data →
      BlksB σs T sc m0 ((cP n).envAt k g st.data) [(rD + 3, 0, 24)] g σ st.data := fun σ hx => XP_blks hx
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := rsP ++ [(172, 24)]) h hS8 hA (cP_rs n) (cP_dirty n) hb
  have hlen := h.nPlacements
  have hlt64 := pl_lt hpl0 (by rw [hlen]; omega) hpn
  set len := (pairsUpTo a.layout.placements (n - 1)).length
  have hpairs : pairsUpTo a.layout.placements n = pairsUpTo a.layout.placements (n - 1) ++ [(n - 1, p)] := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pairsUpTo_succ, show m + 1 - 1 = m by omega] at *
    rw [hpn]
    rfl
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  unfold fP at hf
  rcases Bool.or_eq_true _ _ |>.mp hf with hs | hf
  · rcases leafOkB_cases hl with ⟨i, hs', hi, hrsp⟩ | ⟨i, e, hs', hi, -⟩ | ⟨l, e, hs', -⟩
    · rw [hs'] at hpc
      exact (stop_leaf hp hA (by rfl) hm hrsp (List.contains_iff_mem.mp hi) hpc).mono fun _ h => .inr h
    · unfold stopLf at hs
      rw [hs'] at hs
      simp only at hs
      rw [hs] at hi
      cases hi
    · unfold stopLf at hs
      rcases hs' with hs' | hs' <;> rw [hs'] at hs <;> cases hs
  · simp only [Bool.and_eq_true] at hf
    obtain ⟨hE, hpair⟩ := hf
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
      simp only [tgtP, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := cB n }
      set env := (cP n).envAt k g st.data
      set g' := gOf (σB e lf.S) env with hg'
      have hgv := σIs_gOf hσ env
      have hlow : ∀ j, j ≠ 168 → g' j = g j := fun j hj => by
        rw [hg', hgv]
        simp only [List.lookup, show (j == 168) = false from beq_false_of_ne hj, Option.getD_none]
        rfl
      have h168' : g' 168 = g 168 + 1#64 := by rw [hg', hgv]; rfl
      have hreg3 : env.regions[rD + 3]? = some (g 172, 24) := by
        show ((cP n).regions g)[rD + 3]? = _
        rw [Cut.regions_get, cP_rs]
        rfl
      unfold pairIn at hpair
      simp only [Bool.and_eq_true] at hpair
      obtain ⟨⟨hw0, hw8⟩, hw16⟩ := hpair
      have hu0 : UsizeAt st1.data.dmem (off (g 172) 0) (n - 1) :=
        usize_of_words hm hw0 hreg3 (by decide) (by
          show (BitVec.ofNat 64 (n - 1)).toNat = n - 1
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega))
      have hu8 : UsizeAt st1.data.dmem (off (g 172) 8) p.variableCount :=
        usize_of_words hm hw8 hreg3 (by decide) (by
          show (g 169).toNat = _
          rw [h169, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hlt64.1)
      have hu16 : UsizeAt st1.data.dmem (off (g 172) 16) p.index :=
        usize_of_words hm hw16 hreg3 (by decide) (by
          show (g 170).toNat = _
          rw [h170, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hlt64.2)
      have hlen1 : (g' 168).toNat = len + 1 := by
        rw [h168', BitVec.toNat_add, h168]
        have : len < 2 ^ 64 := by
          have := hpb0.2.2.1
          omega
        simp only [BitVec.toNat_ofNat]
        omega
      refine .done _ (.inl ⟨g', edgeB (e := e) (X := XP σs T sc m0 a n) (X' := XB σs T sc m0 a n)
        (xs := rsP ++ [(172, 24)]) (ys := rsP) (dx := [(rD + 3, 0, 24)]) (ax := []) (bx := []) h hS8 hRO
        (cP_rs n) (cP_dirty n) (cP_alookup n) (cP_dirtyIn n) (cB_rs n) (cB_bounds n)
        (cB_aliases n) hA hb hm hpc (fun _ h => absurd h List.not_mem_nil) hok hcov
        (by rw [hpB]; exact fresh2_none (by rw [cB_rs]; decide))
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        fun σ _ hx hkb _ hgp => ?_⟩)
      obtain ⟨hx829, h171, -, -, -, hlt', hpb, -, -⟩ := hx
      have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
      have hnwB : NoWrap (g 166) (24 * (g 167).toNat) := (hpb.1.1 _ hmem (by omega)).1.1.2.2.2.1
      have hnw3 : NoWrap (g 172) 24 := by
        rw [h172]
        exact noWrap_slot hnwB (by omega)
      have hel := pairsB_walk h hS8 hA (cP_rs n) (cP_dirty n) hB.2.2.2.1 hx829 hpb (by omega)
        (fun q hq hin => by
          have h3 := inRange_of_inLim hreg3 hnw3 (Nat.le_refl _) hq
          rw [h172] at h3
          obtain ⟨j, hj, hj'⟩ := inRange_eq h3
          obtain ⟨i, hi, hi'⟩ := inRange_eq hin
          rw [hi', addr_add] at hj'
          have e := congrArg BitVec.toNat hj'
          unfold NoWrap at hnwB
          rw [toNat_addNoCarry (by omega), toNat_addNoCarry (by omega)] at e
          omega) hm (writes_of_edgeOk2' hok)
      have he : ∀ j < 164, g' j = g j := fun j hj => hlow j (by omega)
      have hLU : LU a g' 27 = LU a g 27 := LU_congr_lt fun i hi => he i (by omega)
      refine ⟨(hx829.keep hkb (fun _ h => h) hgp).congr he, (hlow 171 (by omega)).trans
        (h171.trans (hlow 40 (by omega)).symm), hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (g' 168).toNat = _
        rw [hpairs, hlen1]
        simp [len]
      · show _ ≤ (g' 167).toNat
        rw [hpairs, hlow 167 (by omega)]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [hpairs]
        simp
      · show Blks σs T sc m0 (LU a g' 27 ++ [(g' 166, 24 * (g' 167).toNat)]) σ st1.data
        rw [hLU, hlow 166 (by omega), hlow 167 (by omega)]
        exact hpb.1.keep hkb (fun _ h => h) hgp
      · show ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g' 166) _
        rw [hpairs, hlow 166 (by omega)]
        intro i hi
        simp only [List.map_append, List.length_append, List.length_map, List.map_cons, List.map_nil,
          List.length_singleton] at hi ⊢
        rcases Nat.lt_or_ge i len with hi' | hi'
        · rw [List.getElem_append_left (by simpa using hi')]
          exact hel i (by simpa using hi')
        · have hi0 : i = len := by simp only [len] at hi' ⊢; omega
          subst hi0
          rw [List.getElem_append_right (by simp [len])]
          simp only [List.length_map]
          rw [show off (g 166) (24 * len) = g 172 from h172.symm]
          simp only [len, Nat.sub_self, List.getElem_cons_zero]
          show ProverAsm.Contract.Sort.TripleAt st1.data.dmem (g 172) (n - 1, p.variableCount, p.index)
          refine ⟨by simpa using hu0, ?_, ?_⟩
          · exact hu8
          · exact hu16
      · show 24 * (g' 167).toNat < 2 ^ 63 ∧
          (g' 26 = 0 ∨ (g' 166, 24 * (g' 167).toNat) ≠ (g' 22, 8 * (g' 26).toNat))
        rw [hlow 167 (by omega), hlow 166 (by omega), hlow 22 (by omega), hlow 26 (by omega)]
        exact hpb.2.2
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

end

end

end ProverAsm.Layout.X64.Build
