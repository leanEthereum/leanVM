module

public import ProverAsm.Layout.X64.Build.S2BScan

/-!
# `split_stack` (S2), its placements' scan: before the first stacked placement

`c829` is `c829P` once ghost 41, the start's placements' count, is `210` (`start_g41`, `at2_c829P`). From there the
scan reads placement `k` at `cA k` while none before it is stacked (`XA`): a `None` goes on to `cA (k + 1)`
(`cA_none_step`).

- `BuildPre.nPlacements`: the layout's `210` placements;
- `start_g41`, `at2_c829P`: the count `210`, `c829` as `c829P`;
- `XA`: the facts at `cA k`; `c829P_step`: to `cA 0`; `cA_none_step`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The layout's placements, one a column** (`BuildPre`'s clause): `210`. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.nPlacements
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) : a.layout.placements.length = 210 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by decide)

end

/-! ## The count -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The start's ghost 41 is the placements' count `210`**: the length word of the layout's `Vec` at `72`. -/
theorem start_g41 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) : g 41 = 210#64 := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 8 := by
    show ((c0.regions (startG it m0))[0]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have ha : (c0.envAt k (startG it m0) m0).base 0 + BitVec.ofNat 64 (2440 + 88) =
      off (off (proveBuildLoc.layout m0) 72) 16 := by
    rw [hb, Fragment.fragBase_add m0 (by omega), show 2440 + 88 - 8 = 2432 + 72 + 16 by omega]
    unfold off
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    rfl
  obtain ⟨-, -, -, -, ⟨-, -, -, ⟨p, ⟨cap, -, -, hl16, -⟩, -⟩, -⟩⟩ := h.args
  rw [hσ 41 (by omega) (by omega), show sv σ0 41 = .load 0 2528 8 from rfl]
  refine (NativeRustcProverX64.Transcript.load_word (w := a.layout.placements.length.toUInt64) ?_).trans ?_
  · rw [show (2528 : Nat) = 2440 + 88 from rfl, ha]
    exact hl16.2
  · rw [h.nPlacements]
    rfl

end

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **At `c829` with ghost 41 `210`** is at `c829P`. -/
theorem at2_c829P (hA : At2 k m0 fsz Out H c829 P g st) (h41 : g 41 = 210#64) :
    At2 k m0 fsz Out H c829P P g st :=
  { hA with
    m := { hA.m with
      known := fun w hw i hi => by
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
        by_cases hc : (w0.v == .var 41) = true
        · have e : sub41 w0 = { w0 with v := .lit 210 } := by simp only [sub41, hc, ↓reduceIte]
          rw [e] at hi ⊢
          have := hA.m.known w0 hw0 i hi
          rw [show w0.v = .var 41 from beq_iff_eq.mp hc] at this
          refine this.trans ?_
          show some (Sym.byteOf (g 41) i) = some (Sym.byteOf (BitVec.ofNat 64 210) i)
          rw [h41]
        · have e : sub41 w0 = w0 := by simp only [sub41, hc, Bool.false_eq_true, ↓reduceIte]
          rw [e] at hi ⊢
          exact hA.m.known w0 hw0 i hi } }

end

/-! ## Before the first stacked placement -/

section
variable [Kraken.Labels]

/-- **At `cA k`**: the allocations' blocks (`X829`), the placements at ghost 171 the start's at 40, the first `k`
unplaced. -/
def XA (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ k ≤ 210 ∧ ∀ i < k, a.layout.placements.getD i none = none

/-- `X829` reads no ghost from 164 on. -/
theorem X829.congr {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
    {g g' : Nat → BitVec 64} {σ : RtState} {d : MachineData} (h : X829 σs T sc m0 a g σ d)
    (he : ∀ j < 164, g' j = g j) : X829 σs T sc m0 a g' σ d :=
  ⟨h.1.congr fun j hj => he j (by omega), h.2.1.congr fun j hj => he j (by omega), by
    rw [LU_congr_lt fun i hi => he i (by omega)]
    exact h.2.2⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- What `cA k` asks of its blocks: the allocations' `Vec` buffers. -/
theorem XA_blks {n : Nat} {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} {env : Env}
    (hx : XA σs T sc m0 a n g σ d) : BlksB σs T sc m0 env [] g σ d :=
  ⟨⟨fun _ => hx.1.2.2.1 _ (by simp [LU, LO, L1]) (by simp), fun _ => hx.1.2.2.1 _ (by simp [LU]) (by simp)⟩,
    fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil⟩

/-- **The placements, a region of a cut of the placements** (`rD + 2`, read-only, not born) are `Fresh2`: data
memory, apart from the cut's regions that are not read-only (the frame, `IN_TASK`, the `Pool` and the allocations'
`Vec` buffers), none of the outer memory. -/
theorem fresh2_pl (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} (hBr : B.rs = rsB rsP) (hBro : B.ro = roD ++ [rD + 2]) (hBb : rD + 2 ∉ B.born)
    (h17 : g' 17 = Fragment.fragBase m0) (h56 : g' 56 = tb + addrOf inTaskDtpoffLabel) (h83 : g' 83 = pool)
    {σ : RtState} {d : MachineData} (hk : Kept m0.dmem d.dmem) (hb : VecBlks σs T sc m0 true true g' σ d)
    (hpl : PlAt a m0 (g' 171) a.layout.placements d.dmem) (hn : a.layout.placements.length = 210) :
    Fresh2 m0 d (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) B g' (rD + 2) := by
  have hreg : ∀ r, (B.regions g')[r]? = ((rsB rsP)[r]?).map fun p : Nat × Nat => (g' p.1, p.2) := fun r => by
    rw [Cut.regions_get, hBr]
  intro r hr b n hrb
  rw [hreg] at hrb
  have hr' : r = rD + 2 := by
    rcases Nat.lt_or_ge r (rD + 3) with h1 | h1
    · omega
    · rw [List.getElem?_eq_none (by show (rsB rsP).length ≤ r; exact h1)] at hrb
      cases hrb
  subst hr'
  rw [show (rsB rsP)[rD + 2]? = some (171, 5040) from rfl, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hrb
  obtain ⟨rfl, rfl⟩ := hrb
  have h5040 : 24 * a.layout.placements.length = 5040 := by rw [hn]
  have hnw : NoWrap (g' 171) 5040 := h5040 ▸ hpl.1
  have hby : ∀ q, InRange (g' 171) 5040 q → PlByte a m0 q := fun q hq => hpl.2.1 q (h5040 ▸ hq)
  refine ⟨fun i hi => ?_, hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => plByte_notOut h (hby _ (inR _ hi)),
    fun hb' => absurd hb' hBb⟩
  · exact hk _ (hby _ (inR _ hi)).2.2
  · have hr2 : r2 ∉ roD ++ [rD + 2] := by
      rw [← hBro]
      exact hro.resolve_left fun h => h (by rw [hBro]; simp)
    have hlt : r2 < rD + 2 := by
      rcases Nat.lt_or_ge r2 (rD + 3) with h1 | h1
      · omega
      · rw [hreg, List.getElem?_eq_none (by show (rsB rsP).length ≤ r2; exact h1)] at hb2
        cases hb2
    have hcase : ∀ r < rD + 2, r ∉ roD ++ [rD + 2] → r = 0 ∨ r = 4 ∨ r = rPool ∨ r = rD ∨ r = rD + 1 := by decide
    have hpos : 0 < n2 := by
      rw [hreg] at hb2
      obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb2
      rw [← (Prod.mk.inj he).2]
      exact (by decide : ∀ q ∈ rsB rsP, 0 < q.2) q (List.mem_of_getElem? hq)
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hpos hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    have hq := hby _ (inR _ hi)
    have hin : InRange b2 n2 (g' 171 + BitVec.ofNat 64 i) := by rw [hj']; exact inR _ hj
    rw [hreg] at hb2
    rcases hcase r2 hlt hr2 with rfl | rfl | rfl | rfl | rfl
    · rw [show (rsB rsP)[0]? = some (17, 2896) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        h17] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact plByte_notFrag h hS8 hq hin
    · rw [show (rsB rsP)[4]? = some (56, 1) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        h56] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact (h.inputs hq.1).2.2.2.2.2.2.2 hin
    · rw [show (rsB rsP)[rPool]? = some (83, 640) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        h83] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact (h.inputs hq.1).2.2.2.1 (PoolW.mem (T := T) (wp := wp) (d := m0.dmem) (.inl hin))
    · rw [show (rsB rsP)[rD]? = some (98, 864) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact plByte_walk h hS8 hq (σ := σ) (d := d) (.inr (.inr ⟨_, (hb.1 rfl).1, (hb.1 rfl).2, hin⟩))
    · rw [show (rsB rsP)[rD + 1]? = some (99, 648) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact plByte_walk h hS8 hq (σ := σ) (d := d) (.inr (.inr ⟨_, (hb.2 rfl).1, (hb.2 rfl).2, hin⟩))

omit [Host] in
theorem c829P_rs : c829P.rs = rsB [] := rfl
omit [Host] in
theorem c829P_dirty : c829P.dirty = dirtyS2 true true ++ [] := (List.append_nil _).symm
omit [Host] in
theorem c829P_aliases : c829P.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
omit [Host] in
theorem c829P_dirtyIn : dirtyIn c829P = true := by decide +kernel
omit [Host] in
theorem cA_rs (k : Nat) : (cA k).rs = rsB rsP := rfl
omit [Host] in
theorem cA_bounds (k : Nat) : (cA k).bounds = boundsD ++ [] := rfl
omit [Host] in
theorem cA_aliases (k : Nat) : (cA k).aliases = aliasD ++ [] := rfl
omit [Host] in
theorem cA_ro (k : Nat) : (cA k).ro = roD ++ [rD + 2] := rfl
omit [Host] in
theorem cA_born (k : Nat) : rD + 2 ∉ (cA k).born := by
  show rD + 2 ∉ [rPool, rD, rD + 1] ++ []
  decide

/-- **The scan's start** (`c829P`): to `cA 0`, the placements at ghost 171. -/
theorem c829P_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hw : walkOkBG c829P tgt829 f829 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R c829P (X829 σs T sc m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cA 0) (XA σs T sc m0 a 0) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ0, -, -⟩, -⟩, h83, -⟩ := id hA.p
  have hb : ∀ σ, X829 σs T sc m0 a g σ st.data → BlksB σs T sc m0 (c829P.envAt k g st.data) [] g σ st.data :=
    fun σ hx => ⟨⟨fun _ => hx.2.2.1 _ (by simp [LU, LO, L1]) (by simp), fun _ => hx.2.2.1 _ (by simp [LU]) (by simp)⟩,
      fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil⟩
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := []) (dx := []) h hS8 hA c829P_rs c829P_dirty hb
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  unfold f829 at hf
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
  · unfold edgeTo atI at hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨hs, hσ⟩, hpB⟩ := hf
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
      simp only [tgt829, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := cA 0, extra := fun S => [(171, .bin .sub .W64 (rg S .r15) (.lit 5040))] }
      set g' := gOf (σB e lf.S) (c829P.envAt k g st.data) with hg'
      have hgv := σIs_gOf hσ (c829P.envAt k g st.data)
      have hlow : ∀ j, j ≠ 171 → g' j = g j := fun j hj => by
        rw [hg', hgv]
        simp only [List.lookup, show (j == 171) = false from beq_false_of_ne hj, Option.getD_none]
        rfl
      have h171 : g' 171 = g 40 := by
        rw [hg', hgv]
        show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 5040)) (BitVec.ofNat 64 5040) = g 40
        simp [BinOp.apply]
      have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
      have hs1 := hm.sameOutside_within hA.wf (writes_of_edgeOk2' hok)
      have hpl1 : PlAt a m0 (g' 171) a.layout.placements st1.data.dmem := by
        rw [h171]
        refine hpl0.keep fun q hq => hs1 q fun hw => ?_
        obtain ⟨⟨⟨-, σ, ⟨-, hx⟩, -⟩, -⟩, -⟩ := id hA.p
        exact plByte_walk h hS8 hq (limB_byte (xs := []) (dx := []) h hA c829P_rs c829P_dirty
          hB.2.2.2.1 (hb σ hx).1 (hb σ hx).2 hw)
      have hx93 : ∀ q ∈ e.extra lf.S, 93 ≤ q.1 := fun q hq => by
        rw [List.mem_singleton.mp hq]
        show 93 ≤ 171
        decide
      refine .done _ (.inl ⟨g', edgeB (e := e) (X := X829 σs T sc m0 a) (X' := XA σs T sc m0 a 0)
        (xs := []) (ys := rsP) (dx := []) (ax := []) (bx := []) h hS8 hRO c829P_rs
        c829P_dirty c829P_aliases c829P_dirtyIn (cA_rs 0) (cA_bounds 0) (cA_aliases 0) hA hb hm hpc
        hx93 hok hcov ?_ (fun _ h => absurd h List.not_mem_nil)
        (fun _ h => absurd h List.not_mem_nil) ?_⟩)
      · rw [hpB]
        obtain ⟨⟨⟨-, σ, ⟨hr, hx⟩, -⟩, -⟩, -⟩ := id hA.p
        obtain ⟨-, hkb, -, hgp⟩ := runB_walk h hS8 hRO hA c829P_rs c829P_dirty hB.2.2.2.1 hr (hb σ hx).1
          (hb σ hx).2 hm (writes_of_edgeOk2' hok)
        have hv := (hb σ hx).1.keep hkb (fun _ h => h) hgp
        have hv' : VecBlks σs T sc m0 true true g' σ st1.data :=
          ⟨fun _ => by rw [hlow 98 (by omega)]; exact hv.1 rfl, fun _ => by rw [hlow 99 (by omega)]; exact hv.2 rfl⟩
        exact fresh2_pl h hS8 (cA_rs 0) (cA_ro 0) (cA_born 0) ((hlow 17 (by omega)).trans (Fragment.base17 hA))
          ((hlow 56 (by omega)).trans hB.2.2.2.1) ((hlow 83 (by omega)).trans h83) (hA.kept.trans hk1) hv' hpl1
          h.nPlacements
      · intro σ hr hx hkb hk hgp
        have hx1 : X829 σs T sc m0 a g σ st1.data := ⟨hx.1, hx.2.1, hx.2.2.keep hkb (fun _ h => h) hgp⟩
        exact ⟨hx1.congr fun j hj => hlow j (by omega), (h171.trans (hlow 40 (by omega)).symm), Nat.zero_le _,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

end

end

end ProverAsm.Layout.X64.Build
