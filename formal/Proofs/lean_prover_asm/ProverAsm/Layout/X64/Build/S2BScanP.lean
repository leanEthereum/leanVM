module

public import ProverAsm.Layout.X64.Build.S2BScanR

/-!
# `split_stack` (S2), its placements' scan: to a push

The edge to the push of placement `n - 1` (`cP n`, `XP`) from a scan's head after the first stacked placement or from
`do_reserve_and_handle`'s return: the next pair's slot, right past the pairs in their block, a born region
(`push_edge`).

- `cP_rs`, `cP_bounds`, `cP_aliases`;
- `push_edge`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

theorem cP_rs (n : Nat) : (cP n).rs = rsB (rsP ++ [(172, 24)]) := rfl
theorem cP_bounds (n : Nat) : (cP n).bounds = boundsD ++ [] := rfl
theorem cP_aliases (n : Nat) : (cP n).aliases = aliasD ++ [(slotS, rD + 3, 0)] := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **The edge to the push** of placement `n - 1` from a cut `A` of the placements whose only region past the
allocations' is the placements: the pairs, fewer than the capacity, stay in their block, and the next pair's slot
(ghost 172), right past them, is a born region of `cP n`. -/
theorem push_edge (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {A : Cut2}
    (hAr : A.rs = rsB rsP) (hAd : A.dirty = dirtyS2 true true ++ []) (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hAin : dirtyIn A = true)
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R A X g st) {n : Nat} (hn0 : 0 < n) (hn : n ≤ 210)
    (hX : ∀ σ, X g σ st.data → X829 σs T sc m0 a g σ st.data ∧ g 171 = g 40 ∧
      (g 168).toNat = (pairsUpTo a.layout.placements (n - 1)).length ∧
      (pairsUpTo a.layout.placements (n - 1)).length < (g 167).toNat ∧
      PairsB σs T sc m0 a (pairsUpTo a.layout.placements (n - 1)) g σ st.data)
    {p : Placement} (hpn : a.layout.placements.getD (n - 1) none = some p)
    {lf : Leaf} {st1 : MachineState} (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : st1.pc = Host.addrOf (k + (eP n).B.i))
    (hok : edgeOk2 (σB (eP n) lf.S) A (eP n).B (pB (σB (eP n) lf.S) [] A (eP n).B) lf.S (limS2 A) = true)
    (hcov : (covL A (pB (σB (eP n) lf.S) [] A (eP n).B) A.dirty).all (covered (σB (eP n) lf.S) [] A (eP n).B) = true)
    (hpB : pB (σB (eP n) lf.S) [] A (eP n).B = rD + 3)
    (hlow : ∀ j, j ≠ 169 → j ≠ 170 → j ≠ 172 → gOf (σB (eP n) lf.S) (A.envAt k g st.data) j = g j)
    (h169 : gOf (σB (eP n) lf.S) (A.envAt k g st.data) 169 = BitVec.ofNat 64 p.variableCount)
    (h170 : gOf (σB (eP n) lf.S) (A.envAt k g st.data) 170 = BitVec.ofNat 64 p.index)
    (h172 : gOf (σB (eP n) lf.S) (A.envAt k g st.data) 172 =
      g 166 + BitVec.ofNat 64 (24 * (pairsUpTo a.layout.placements (n - 1)).length)) :
    AtB (k := k) S σs T pool wp tb sc m0 R (cP n) (XP σs T sc m0 a n) (gOf (σB (eP n) lf.S) (A.envAt k g st.data))
      st1 := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  obtain ⟨hx829, h171, h168, hlt, hpb⟩ := hX σ0 hx0
  set len := (pairsUpTo a.layout.placements (n - 1)).length
  set env := A.envAt k g st.data
  set g' := gOf (σB (eP n) lf.S) env with hg'
  have hb : ∀ σ, X g σ st.data → BlksB σs T sc m0 env [] g σ st.data := fun σ hx => X829.blks (hX σ hx).1
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := rsP) (dx := []) h hS8 hA hAr hAd hb
  have hlen := h.nPlacements
  have he : ∀ j, j < 169 ∨ 172 < j → g' j = g j := fun j hj => hlow j (by omega) (by omega) (by omega)
  have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
  have hblk := hpb.1.1 _ hmem (by omega)
  obtain ⟨-, hkb, -, hgp⟩ := runB_walk h hS8 hRO hA hAr hAd hB.2.2.2.1 hr0 (hb σ0 hx0).1
    (hb σ0 hx0).2 hm (writes_of_edgeOk2' hok)
  have hblk1 := hblk.keep hkb hblk.1.1.1 hgp
  have hnw := hblk.1.1.2.2.2.1
  have hslot : NoWrap (g 166 + BitVec.ofNat 64 (24 * len)) 24 := noWrap_slot hnw (by omega)
  have hfr : Fresh2 m0 st1.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (cP n) g'
      (rD + 3) := by
    refine fresh2_in h hS8 (B := cP n) (p := rD + 3) rfl
      (by show rD + 3 ∈ [rPool, rD, rD + 1] ++ [rD + 3]; decide) (xb := g' 172) (xn := 24)
      (by rw [Cut.regions_get, cP_rs]; rfl) (by decide) (by rw [h172]; exact hslot)
      (y := (g 166, 24 * (g 167).toNat)) (fun j hj => by rw [h172]; exact inR2 _ (by omega)) hblk1.1
      fun r2 b2 n2 hne2 hb2 => ?_
    have hb2' := hb2
    rw [Cut.regions_get, cP_rs] at hb2'
    have hap : ∀ x ∈ LU a g 27, 0 < x.2 → ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ InRange x.1 x.2 q :=
      fun x hx' _ q h1 h2 => (List.pairwise_append.mp hpb.1.2).2.2 _ hx' _ (List.mem_singleton_self _) _ h2 h1
    rcases (show r2 < rD ∨ r2 = rD ∨ r2 = rD + 1 ∨ r2 = rD + 2 ∨ rD + 3 < r2 by omega) with
      hr2 | rfl | rfl | rfl | hr2
    · refine .inl ⟨?_, fun j hj => ?_⟩
      · rw [rsB_lt _ (by omega), rsS2_lt _ _ hr2] at hb2'
        obtain ⟨q, hq, he'⟩ := Option.map_eq_some_iff.mp hb2'
        rw [← (Prod.mk.inj he').2]
        exact (rsD_ok q (List.mem_of_getElem? hq)).2
      · have hrb : env.regions[r2]? = some (b2, n2) := by
          show (A.regions g)[r2]? = _
          rw [Cut.regions_get, hAr, rsB_lt _ (by omega)]
          rw [rsB_lt _ (by omega)] at hb2'
          rw [← hb2']
          rcases (show ∃ q, (rsS2 true true)[r2]? = q from ⟨_, rfl⟩) with ⟨q, hq⟩
          rw [hq]
          cases q with
          | none => rfl
          | some q =>
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
            refine ⟨(he q.1 ?_).symm, trivial⟩
            rw [rsS2_lt _ _ hr2] at hq
            have := (rsD_ok q (List.mem_of_getElem? hq)).1
            omega
        obtain ⟨h1, h2, -, h4⟩ := rsD_start h hS8 hA (rest := (rsS2 true true).drop rD ++ rsP)
          (by rw [hAr]; exact rsB_eq rsP) hAl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h83 h87 hr2 hrb hj
        exact ⟨h1, h2, h4⟩
    · rw [show (rsB (rsP ++ [(172, 24)]))[rD]? = some (98, 864) from rfl, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, he 98 (by omega)] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      exact .inr ⟨by decide, hap (g 98, 864) (by simp [LU, LO, L1]) (by simp)⟩
    · rw [show (rsB (rsP ++ [(172, 24)]))[rD + 1]? = some (99, 648) from rfl, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, he 99 (by omega)] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      exact .inr ⟨by decide, hap (g 99, 648) (by simp [LU]) (by simp)⟩
    · rw [show (rsB (rsP ++ [(172, 24)]))[rD + 2]? = some (171, 5040) from rfl, Option.map_some,
        Option.some.injEq, Prod.mk.injEq, hlow 171 (by decide) (by decide) (by decide)] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      refine .inl ⟨by decide, fun j hj => ?_⟩
      have hq : PlByte a m0 (g 171 + BitVec.ofNat 64 j) := by
        rw [h171]
        exact hpl0.2.1 _ (by rw [hlen]; exact inR _ hj)
      exact ⟨(h.inputs hq.1).1, hq.2.2, fun y hy hin => (plByte_fixed h hq).2.2.1 ⟨y, hy, hin⟩⟩
    · rw [List.getElem?_eq_none (by show (rsB (rsP ++ [(172, 24)])).length ≤ r2; exact hr2)] at hb2'
      cases hb2'
  refine edgeB (e := eP n) (X := X) (X' := XP σs T sc m0 a n) (xs := rsP) (ys := rsP ++ [(172, 24)]) (dx := [])
    (ax := [(slotS, rD + 3, 0)]) (bx := []) h hS8 hRO hAr hAd hAa hAin
    (cP_rs n) (cP_bounds n) (cP_aliases n) hA hb hm hpc
    (fun q hq => by
      simp only [eP, List.mem_singleton] at hq
      rw [hq]
      decide) hok hcov (by rw [hpB]; exact hfr) ?_ (fun _ h => absurd h List.not_mem_nil) ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    have hl' : (((cP n).envAt k g' st1.data).vars 168).toNat = len := by
      show (g' 168).toNat = len
      rw [he 168 (by omega)]
      exact h168
    show slotS.eval ((cP n).envAt k g' st1.data) =
      (((cP n).regions g')[rD + 3]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
    rw [pairSlot_eval hl', Cut.regions_get, cP_rs, show (rsB (rsP ++ [(172, 24)]))[rD + 3]? = some (172, 24) from rfl,
      Option.map_some, Option.map_some, Option.getD_some, h172]
    show g' 166 + _ = _
    rw [he 166 (by omega)]
    simp
  · intro σ' _ hx' hkb' _ hgp'
    obtain ⟨hx829', h171', h168', hlt', hpb'⟩ := hX σ' hx'
    have hel := pairsB_walk h hS8 hA hAr hAd hB.2.2.2.1 hx829' hpb' (by omega)
      (fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil) hm (writes_of_edgeOk2' hok)
    refine ⟨X829.congr (hx829'.keep hkb' (fun _ h => h) hgp') fun j hj => he j (by omega),
      (hlow 171 (by decide) (by decide) (by decide)).trans (h171'.trans (he 40 (by omega)).symm), hn0, hn, ?_, ?_,
      ⟨?_, ?_, ?_⟩, ⟨p, hpn, h169, h170⟩, ?_⟩
    · show (g' 168).toNat = _
      rw [he 168 (by omega)]
      exact h168'
    · show _ < (g' 167).toNat
      rw [he 167 (by omega)]
      exact hlt'
    · have hLU : LU a g' 27 = LU a g 27 := LU_congr_lt fun i hi => he i (by omega)
      show Blks σs T sc m0 (LU a g' 27 ++ [(g' 166, 24 * (g' 167).toNat)]) σ' st1.data
      rw [hLU, he 166 (by omega), he 167 (by omega)]
      exact hpb'.1.keep hkb' (fun _ h => h) hgp'
    · show ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g' 166) _
      rw [he 166 (by omega)]
      exact hel
    · show 24 * (g' 167).toNat < 2 ^ 63 ∧
        (g' 26 = 0 ∨ (g' 166, 24 * (g' 167).toNat) ≠ (g' 22, 8 * (g' 26).toNat))
      rw [he 167 (by omega), he 166 (by omega), he 22 (by omega), he 26 (by omega)]
      exact hpb'.2.2
    · show g' 172 = g' 166 + _
      rw [h172, he 166 (by omega)]

end

end

end ProverAsm.Layout.X64.Build
