module

public import ProverAsm.Layout.X64.Build.S2BCall
public import ProverAsm.Model.Witness.Columns.Order
public import ProverAsm.Layout.X64.Build.S3Step

/-!
# `split_stack` (S2), its placements' scan: the heads before the first stacked placement

At `cA k` (`XA`) the placements before `k` are `None`. Placement `k` `None` goes on to `cA (k + 1)`; `Some p`
calls `malloc` of `4` pairs, to `cM1 k` (`XM1`: `p`'s words at ghosts 169, 170, the block null or new); past the
last, the scan joins at `c907b` with no pairs (`X907`: the pairs, `split_stack`'s `order`, are the placed columns
sorted by index, `placedOrder`).

- `pairsUpTo`, `tri`, `placedOrder_short`: the placed columns among the first `k`, a pair's three words;
- `PairsB`, `PairsAt`, `X907`: the pairs at the join;
- `rod_notOut`, `fresh2_lcpi1`: `.LCPI325_1`, a region of the join;
- `XM1`, `cA_step`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverAsm.Model.Witness.Columns (placedCols placedCols_eq_range placedOrder placedOrder_perm)
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

/-! ## The pairs -/

/-- The placed columns among the first `k` placements, in column order. -/
def pairsUpTo (pl : List (Option Placement)) (k : Nat) : List (Nat × Placement) :=
  (List.range k).filterMap fun i => (pl.getD i none).map (i, ·)

/-- A pair `(i, p)` as `split_stack`'s `order` holds it: `i`, `p.variables`, `p.index`. -/
def tri (x : Nat × Placement) : Nat × Nat × Nat := (x.1, x.2.variableCount, x.2.index)

theorem pairsUpTo_succ (pl : List (Option Placement)) (k : Nat) :
    pairsUpTo pl (k + 1) = pairsUpTo pl k ++ ((pl.getD k none).map (k, ·)).toList := by
  unfold pairsUpTo
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases pl.getD k none <;> rfl

/-- No placed column among the first `k`: no pairs. -/
theorem pairsUpTo_nil {pl : List (Option Placement)} {k : Nat} (h : ∀ i < k, pl.getD i none = none) :
    pairsUpTo pl k = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairsUpTo_succ, ih fun i hi => h i (by omega), h k (by omega)]
    rfl

/-- At most one placed column: `placedOrder` is the placed columns. -/
theorem placedOrder_short {pl : List (Option Placement)} (h : (placedCols pl).length ≤ 1) :
    placedOrder pl = placedCols pl := by
  have hp := placedOrder_perm pl
  match hc : placedCols pl, h with
  | [], _ => rw [hc] at hp; exact hp.eq_nil
  | [x], _ => rw [hc] at hp; exact List.perm_singleton.mp hp

/-- All the placements: `placedCols`. -/
theorem pairsUpTo_length (pl : List (Option Placement)) : pairsUpTo pl pl.length = placedCols pl :=
  (placedCols_eq_range pl).symm

section
variable [Kraken.Labels]

/-- **The pairs `ps` in a block** at ghost 166 of capacity ghost 167, `24` bytes a pair: handed out along the
fragment, apart from the allocations' blocks, below `2^63` bytes, not `g_powers`' buffer (ghosts 22, 26). -/
def PairsB (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (ps : List (Nat × Placement))
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  Blks σs T sc m0 (LU a g 27 ++ [(g 166, 24 * (g 167).toNat)]) σ d ∧
    ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 d.dmem (g 166) (ps.map tri) ∧
    24 * (g 167).toNat < 2 ^ 63 ∧ (g 26 = 0 ∨ (g 166, 24 * (g 167).toNat) ≠ (g 22, 8 * (g 26).toNat))

/-- **The pairs at ghost 166**: their length (ghost 168) and capacity (ghost 167), the dangling `8` with no
capacity, else in a block (`PairsB`). -/
def PairsAt (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (ps : List (Nat × Placement))
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  (g 168).toNat = ps.length ∧ ps.length ≤ (g 167).toNat ∧
    ((g 167 = 0 ∧ g 166 = 8#64) ∨ PairsB σs T sc m0 a ps g σ d)

/-- **At the join `c907b`**: the allocations' blocks (`X829`), the placements at ghost 171, the pairs all the
placed columns sorted by index (`placedOrder`). -/
def X907 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ PairsAt σs T sc m0 a (placedOrder a.layout.placements) g σ d

/-- **After the first block's `malloc`** (`cM1 k`): placement `k` the first stacked one, its words at ghosts 169 and
170; the block (ghost 166) null or new, not `g_powers`' buffer. -/
def XM1 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ k < 210 ∧ (∀ i < k, a.layout.placements.getD i none = none) ∧
    (∃ p, a.layout.placements.getD k none = some p ∧ g 169 = BitVec.ofNat 64 p.variableCount ∧
      g 170 = BitVec.ofNat 64 p.index) ∧
    NewB σs T sc m0 (g 166, 96) (LU a g 27) σ d ∧ LiveApart σ d.dmem ∧
    (g 166 = 0 ∨ g 26 = 0 ∨ (g 166, 96) ≠ (g 22, 8 * (g 26).toNat))

end

/-! ## `.LCPI325_1` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A byte of `buildRod` is no outer memory**: not the stack, the runtime's, unmapped, the pool's memory or a
scratch's. -/
theorem rod_notOut (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ buildRod) {i : Nat} (hi : i < r.2) :
    ¬ OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 (r.1 + BitVec.ofNat 64 i) := by
  have hrr : r ∈ ProverAsm.Statement.vtableRegions buildVtables ++
      ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
    List.mem_append_right _ hr
  have hmap0 := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r
    (rod_ro (List.mem_append_right _ hr))).1
  obtain ⟨-, hmap, -, hby⟩ := lab_rod (σ := σs) h hS hrr hmap0
  have hro := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 r
    (rod_ro (List.mem_append_right _ hr))).2 i hi
  have hrod : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (ProverAsm.Statement.vtableRegions buildVtables ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod) :=
    List.mem_append_right _ hrr
  rintro ⟨hd, -⟩
  rcases hd with hs | ho | hn | hp | hf
  · exact (hby i hi).2 (scratchRet_of_scratch hs)
  · exact (hby i hi).1 ho
  · have := hmap i hi
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · exact hro.2 hp
  · rcases hf with ⟨j, hj, hin⟩ | ho | hn
    · have hreg : InRegions (sc.regions T) (r.1 + BitVec.ofNat 64 i) := by
        rcases hin with hin | hin
        · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hin⟩
        · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
            List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩
      exact h.scratchPre _ hreg ⟨_, hrod, inR _ hi⟩
    · exact (hby i hi).1 ho
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this

/-- **`.LCPI325_1`, a region of a cut of the placements** (`rD + 2`, read-only, not born) is `Fresh2`: data
memory, apart from the cut's regions that are not read-only, none of the outer memory. -/
theorem fresh2_lcpi1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} (hBr : B.rs = rsB rsC) (hBro : B.ro = roD ++ [rD + 2]) (hBb : rD + 2 ∉ B.born)
    (h17 : g' 17 = Fragment.fragBase m0) (h56 : g' 56 = tb + addrOf inTaskDtpoffLabel) (h83 : g' 83 = pool)
    (h165 : g' 165 = addrOf ".LCPI325_1")
    {σ : RtState} {d : MachineData} (hk : Kept m0.dmem d.dmem) (hb : VecBlks σs T sc m0 true true g' σ d) :
    Fresh2 m0 d (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) B g' (rD + 2) := by
  have hreg : ∀ r, (B.regions g')[r]? = ((rsB rsC)[r]?).map fun p : Nat × Nat => (g' p.1, p.2) := fun r => by
    rw [Cut.regions_get, hBr]
  have hrr : (addrOf ".LCPI325_1", 16) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
      ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      buildRod := List.mem_append_right _ lcpi1_rod
  have hro0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    (rod_ro (List.mem_append_right _ lcpi1_rod))
  obtain ⟨hnw, hmap, hap, -⟩ := lab_rod (σ := σs) h hS8 hrr hro0.1
  have hfix : ∀ i < 16, Fixed σs T sc m0 a.taken (addrOf ".LCPI325_1" + BitVec.ofNat 64 i) := fun i hi =>
    fixed_rod h ⟨_, List.mem_append_right _ lcpi1_rod, inR _ hi⟩
  intro r hr b n hrb
  rw [hreg] at hrb
  have hr' : r = rD + 2 := by
    rcases Nat.lt_or_ge r (rD + 3) with h1 | h1
    · omega
    · rw [List.getElem?_eq_none (by show (rsB rsC).length ≤ r; exact h1)] at hrb
      cases hrb
  subst hr'
  rw [show (rsB rsC)[rD + 2]? = some (165, 16) from rfl, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, h165] at hrb
  obtain ⟨rfl, rfl⟩ := hrb
  refine ⟨fun i hi => hk _ (hmap i hi), hnw, fun r2 b2 n2 hne hb2 hro => ?_,
    fun _ i hi => rod_notOut h hS8 lcpi1_rod hi, fun hb' => absurd hb' hBb⟩
  have hr2 : r2 ∉ roD ++ [rD + 2] := by
    rw [← hBro]
    exact hro.resolve_left fun h => h (by rw [hBro]; simp)
  have hlt : r2 < rD + 2 := by
    rcases Nat.lt_or_ge r2 (rD + 3) with h1 | h1
    · omega
    · rw [hreg, List.getElem?_eq_none (by show (rsB rsC).length ≤ r2; exact h1)] at hb2
      cases hb2
  have hcase : ∀ r < rD + 2, r ∉ roD ++ [rD + 2] → r = 0 ∨ r = 4 ∨ r = rPool ∨ r = rD ∨ r = rD + 1 := by decide
  have hpos : 0 < n2 := by
    rw [hreg] at hb2
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb2
    rw [← (Prod.mk.inj he).2]
    exact (by decide : ∀ q ∈ rsB rsC, 0 < q.2) q (List.mem_of_getElem? hq)
  refine Classical.byContradiction fun hap' => ?_
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hpos hap'
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have hin : InRange b2 n2 (addrOf ".LCPI325_1" + BitVec.ofNat 64 i) := by rw [hj']; exact inR _ hj
  have hblk : ∀ {x : BitVec 64 × Nat}, Blk σs T sc m0 x σ d → InRange x.1 x.2 (addrOf ".LCPI325_1" + BitVec.ofNat 64 i) →
      False := fun hx hq => (hfix i hi).not_src (fun _ h => absurd h List.not_mem_nil) (src_fresh hx.1 hq)
  rw [hreg] at hb2
  rcases hcase r2 hlt hr2 with rfl | rfl | rfl | rfl | rfl
  · rw [show (rsB rsC)[0]? = some (17, 2896) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      h17] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hap _ ⟨_, List.mem_cons_self, by rwa [← Fragment.fragBase]⟩ ⟨_, List.mem_singleton_self _, inR _ hi⟩
  · rw [show (rsB rsC)[4]? = some (56, 1) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      h56] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hap _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hin⟩ ⟨_, List.mem_singleton_self _, inR _ hi⟩
  · rw [show (rsB rsC)[rPool]? = some (83, 640) from rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      h83] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact (hro0.2 i hi).2 (PoolW.mem (T := T) (wp := wp) (d := m0.dmem) (.inl hin))
  · rw [show (rsB rsC)[rD]? = some (98, 864) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hblk (hb.1 rfl) hin
  · rw [show (rsB rsC)[rD + 1]? = some (99, 648) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hblk (hb.2 rfl) hin

end

/-! ## The step from `cA n` -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem cA_dirty (n : Nat) : (cA n).dirty = dirtyS2 true true ++ [] := rfl
omit [Kraken.Labels] in
theorem dirtyIn_eq {A B : Cut2} (hd : A.dirty = B.dirty) (hr : A.rs = B.rs) : dirtyIn A = dirtyIn B := by
  unfold dirtyIn sizeAt
  rw [hd, show A.toCut.rs = B.toCut.rs from hr]
omit [Kraken.Labels] in
theorem cA_dirtyIn (n : Nat) : dirtyIn (cA n) = true :=
  (dirtyIn_eq (B := cA 0) rfl rfl).trans (by decide +kernel)
omit [Kraken.Labels] in
theorem cA_labels (n : Nat) : (cA n).labels = labs1 := rfl
omit [Kraken.Labels] in
theorem cA_alookup (n : Nat) : (cA n).aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
omit [Kraken.Labels] in
theorem cM1_rs (n : Nat) : (cM1 n).rs = rsB rsP := rfl
omit [Kraken.Labels] in
theorem cM1_bounds (n : Nat) : (cM1 n).bounds = boundsD ++ [] := rfl
omit [Kraken.Labels] in
theorem cM1_aliases (n : Nat) : (cM1 n).aliases = aliasD ++ [] := rfl
omit [Kraken.Labels] in
theorem c907b_rs : c907b.rs = rsB rsC := rfl
omit [Kraken.Labels] in
theorem c907b_ro : c907b.ro = roD ++ [rD + 2] := rfl
omit [Kraken.Labels] in
theorem c907b_born : rD + 2 ∉ c907b.born := by
  show rD + 2 ∉ [rPool, rD, rD + 1] ++ []
  decide
omit [Kraken.Labels] in
theorem c907b_bounds : c907b.bounds = boundsD ++ [] := rfl
omit [Kraken.Labels] in
theorem c907b_aliases : c907b.aliases = aliasD ++ alC := rfl

/-- A condition among a leaf's, its value. -/
theorem cond_of {env : Env} {cs : List (SBool × Bool)} (hc : CondsOk env cs) {c : SBool} {b : Bool}
    (h : hasC cs [(c, b)] = true) : c.eval env = b := by
  have hm : (c, b) ∈ cs := by
    unfold hasC at h
    simpa using h
  exact allOf_mem hc hm

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **The placements' bytes are none of the runtime's and off the callees' stack** (`ExtraOff` of a cut whose only
region past the allocations' is the placements). -/
theorem extraOff_pl (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {env : Env}
    (hreg : ∀ r, rD + 2 ≤ r → ∀ b n, env.regions[r]? = some (b, n) → b = env.base (rD + 2) ∧ n = 5040)
    (hpl : PlAt a m0 (env.base (rD + 2)) a.layout.placements env.mem0) (hn : a.layout.placements.length = 210)
    {σ : RtState} {d : MachineData} (hr : R σ d) : ExtraOff S m0 env σ := by
  intro r hr2 b n hb i hi
  obtain ⟨rfl, rfl⟩ := hreg r hr2 b n hb
  have hq : PlByte a m0 (env.base (rD + 2) + BitVec.ofNat 64 i) := hpl.2.1 _ (by rw [hn]; exact inR _ hi)
  refine ⟨fun ho => ?_, fun hs => (h.inputs hq.1).2.1 (inRange_mono hs (by omega))⟩
  rcases hRO.own hr ho with ho | hu | ⟨_, hx, _⟩
  · exact plByte_notOut h hq ho
  · unfold Unm at hu
    have := hq.2.2
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · cases hx

/-- **The scan's head before the first stacked placement** (`cA n`): placement `n` `None`, to `cA (n + 1)`; `Some`,
`malloc` of the first block, to `cM1 n`; past the last, to the join `c907b` with no pairs. -/
theorem cA_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {n : Nat}
    (hw : walkOkBG (cA n) (tgtA n) (fA n) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cA n) (XA σs T sc m0 a n) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cA (n + 1)) (XA σs T sc m0 a (n + 1)) g st2) ∨
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cM1 n) (XM1 σs T sc m0 a n) g st2) ∨
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R c907b (X907 σs T sc m0 a) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hb : ∀ σ, XA σs T sc m0 a n g σ st.data → BlksB σs T sc m0 ((cA n).envAt k g st.data) [] g σ st.data :=
    fun σ hx => XA_blks hx
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := rsP) (dx := []) h hS8 hA (cA_rs n) (cA_dirty n) hb
  have hpl : PlAt a m0 (((cA n).envAt k g st.data).base (rD + 2)) a.layout.placements
      ((cA n).envAt k g st.data).mem0 := by
    show PlAt a m0 (g 171) a.layout.placements st.data.dmem
    rw [hx0.2.1]
    exact hpl0
  have hlen := h.nPlacements
  have hkeepX : ∀ σ (d : MachineData), X829 σs T sc m0 a g σ st.data → KeepsB σs T sc m0 σ σ st.data d →
      gPowBlocks d.dmem = gPowBlocks st.data.dmem → X829 σs T sc m0 a g σ d :=
    fun σ d hx hkb hgp => ⟨hx.1, hx.2.1, hx.2.2.keep hkb (fun _ h => h) hgp⟩
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  unfold fA at hf
  simp only [Bool.or_eq_true] at hf
  rcases hf with ((hs | hN) | hM) | hX
  · -- a stop
    rcases leafOkB_cases hl with ⟨i, hs', hi, hrsp⟩ | ⟨i, e, hs', hi, -⟩ | ⟨l, e, hs', -⟩
    · rw [hs'] at hpc
      exact (stop_leaf hp hA (by rfl) hm hrsp (List.contains_iff_mem.mp hi) hpc).mono fun _ h => .inr (.inr (.inr h))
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
      simp only [tgtA, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := cA (n + 1) }
      have hg' : gOf (σB e lf.S) ((cA n).envAt k g st.data) = g := σIs_nil hσ _
      have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
      have hA' := edgeB (e := e) (X := XA σs T sc m0 a n) (X' := XA σs T sc m0 a (n + 1))
        (xs := rsP) (ys := rsP) (dx := []) (ax := []) (bx := []) h hS8 hRO (cA_rs n)
        (cA_dirty n) (cA_alookup n) (cA_dirtyIn n) (cA_rs (n + 1)) (cA_bounds (n + 1)) (cA_aliases (n + 1)) hA hb hm hpc
        (fun _ h => absurd h List.not_mem_nil) hok hcov (by rw [hpB]; exact fresh2_none (by rw [cA_rs]; decide))
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        (fun σ _ hx hkb _ hgp => by
          rw [hg']
          exact ⟨hkeepX σ _ hx.1 hkb hgp, hx.2.1, by omega, fun i hi => by
            rcases Nat.lt_or_ge i n with hi' | hi'
            · exact hx.2.2.2 i hi'
            · rw [show i = n by omega]
              exact hnone⟩)
      exact .done _ (.inl ⟨_, hA'⟩)
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
  · -- placement `n` `Some`: `malloc`
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    obtain ⟨⟨⟨hn, hE⟩, hC⟩, hrdi⟩ := hM
    unfold callTo callI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨⟨hs, hrsp⟩, hσ⟩, hpB⟩ := hE
    have ht := tag_eval (by rw [hlen]; exact hn) hpl
    rw [cond_of hc hC] at ht
    obtain ⟨p, hpn⟩ : ∃ p, a.layout.placements[n]'(by rw [hlen]; exact hn) = some p := by
      cases hq : a.layout.placements[n]'(by rw [hlen]; exact hn) with
      | none => rw [hq] at ht; cases ht
      | some p => exact ⟨p, rfl⟩
    have hw169 := plWord_eval (by rw [hlen]; exact hn) hpl hpn
    rcases leafOkB_cases hl with ⟨i, hs', -⟩ | ⟨i, e, hs', -⟩ | ⟨l, e, hs', he, hle, hok, hcov⟩
    · rw [hs] at hs'
      cases hs'
    · rw [hs] at hs'
      cases hs'
    · have hl' : l = "malloc" := by
        rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
        rfl
      subst hl'
      rw [show (cA n).ret = 853 from rfl] at he
      have he' : e = { B := cM1 n, call := some "malloc", res := [(.rax, 166)] } := by
        simp only [tgtA, Option.some.injEq] at he
        exact he.symm
      have heB : e.B = cM1 n := by rw [he']
      have heres : e.res = [(.rax, 166)] := by rw [he']
      have heM : e.resM = [] := by rw [he']
      have hecl : e.clim = [] := by rw [he']
      have hex : ∀ S, e.extra S = [] := fun S => by rw [he']
      rw [heB, heres, heM, hecl] at hok hcov
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB
      simp only at hσ hpB
      rw [show tgtA n 853 = some e from he] at hσ hpB
      simp only [Option.map_some, Option.getD_some, heB, heres] at hσ hpB
      rw [hs] at hpc
      rw [heM] at hpB
      generalize hP : pB (σB e lf.S) (exOf [(.rax, 166)] []) (cA n) (cM1 n) = P at hok hcov hpB
      have hP3 : (cM1 n).rs.length ≤ P := by
        rw [hpB, cM1_rs]
        decide
      have hrdi' : (reg st1.data .rdi).toNat = 96 := by
        unfold regIs at hrdi
        rw [beq_iff_eq] at hrdi
        rw [show reg st1.data .rdi = st1.data.regs.get64 .rdi from rfl, hm.regs _ _ hrdi]
        rfl
      refine (mallocB h hS8 hSr hmal hRO (B := cM1 n) (xs := rsP) (ys := rsP) (dx := []) (ax := [])
        (cA_rs n) (cA_dirty n) (cA_labels n) (cA_alookup n) (cA_dirtyIn n) (cM1_rs n) (cM1_bounds n)
        (cM1_aliases n) rfl rfl (res := 166) (by decide) (lf := lf)
        (σB_ge (e := e) fun q hq => by rw [hex] at hq; exact absurd hq List.not_mem_nil)
        hA hb (fun σ hr _ => extraOff_pl h hRO (fun r hr2 b n' hb' => by
            rw [show ((cA n).envAt k g st.data).regions = (cA n).regions g from rfl, Cut.regions_get, cA_rs] at hb'
            rcases (show r = rD + 2 ∨ rD + 3 ≤ r by omega) with rfl | h3
            · rw [show (rsB rsP)[rD + 2]? = some (171, 5040) from rfl, Option.map_some, Option.some.injEq,
                Prod.mk.injEq] at hb'
              exact ⟨hb'.1.symm, hb'.2.symm⟩
            · rw [List.getElem?_eq_none (by show (rsB rsP).length ≤ r; exact h3)] at hb'
              cases hb') hpl hlen hr)
        hm hpc (by simpa using hrsp) hrdi' (by decide) hP3 hok hcov
        fun σ σ' st2 hx hbuf hR' hkb hgp hla hkl _ hnew => ?_).mono fun _ h => .inr (.inl h)
      set env := (cA n).envAt k g st.data
      set g2 := gC (σB e lf.S) [(.rax, 166)] [] env st2.data
      have hgv := σIs_gOf hσ env
      have hgo : ∀ j, j ≠ 166 → g2 j = (((plW n).lookup j).getD (.var j)).eval env := fun j h1 => by
        rw [show g2 j = gOf (σB e lf.S) env j from gC_gok _ _ _ _ st2.data j (by simp [exOf, h1]), hgv]
      have hlow : ∀ j, j ≠ 166 → j ≠ 169 → j ≠ 170 → g2 j = g j := fun j h1 h2 h3 => by
        rw [hgo j h1]
        simp only [plW, List.lookup, show (j == 169) = false from beq_false_of_ne h2,
          show (j == 170) = false from beq_false_of_ne h3, Option.getD_none]
        rfl
      have he : ∀ j < 164, g2 j = g j := fun j hj => hlow j (by omega) (by omega) (by omega)
      have h166 : g2 166 = reg st2.data .rax := by
        show gC _ [(.rax, 166)] [] env st2.data 166 = _
        simp [gC]
      have hLU : LU a g2 27 = LU a g 27 := LU_congr_lt fun i hi => he i (by omega)
      have hpn' : a.layout.placements.getD n none = some p := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hn), hpn]
        rfl
      refine ⟨X829.congr ⟨hx.1.1, hx.1.2.1, hx.1.2.2.keep hkb hkl hgp⟩ he,
        (hlow 171 (by decide) (by decide) (by decide)).trans (hx.2.1.trans (hlow 40 (by decide) (by decide)
          (by decide)).symm), hn, hx.2.2.2, ⟨p, hpn', ?_, ?_⟩, ?_, hla, ?_⟩
      · rw [hgo 169 (by decide)]
        exact hw169.1
      · rw [hgo 170 (by decide)]
        exact hw169.2
      · rw [hLU, h166]
        exact NewB.of_malloc hx.1.2.2 hnew
      · rw [he 22 (by omega), he 26 (by omega), h166]
        rcases hnew with h0 | ⟨-, hnl⟩
        · exact .inl h0
        · rcases hbuf with h0 | hf
          · exact .inr (.inl h0)
          · exact .inr (.inr fun he' => hnl (he' ▸ hf.1))
  · -- past the last placement: the join, no pairs
    simp only [Bool.and_eq_true, beq_iff_eq] at hX
    obtain ⟨rfl, hE⟩ := hX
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
      simp only [tgtA, Option.map_some, Option.getD_some] at hσ hpB
      set env := (cA 210).envAt k g st.data
      set g' := gOf (σB e907 lf.S) env with hg'
      have hgv := σIs_gOf hσ env
      have hlow : ∀ j, j < 165 ∨ 168 < j → g' j = g j := fun j hj => by
        rw [hg', hgv]
        have h1 : (j == 165) = false := beq_false_of_ne (by omega)
        have h2 : (j == 166) = false := beq_false_of_ne (by omega)
        have h3 : (j == 167) = false := beq_false_of_ne (by omega)
        have h4 : (j == 168) = false := beq_false_of_ne (by omega)
        simp only [List.lookup, h1, h2, h3, h4, Option.getD_none]
        rfl
      have hv : ∀ j v, ([(165, Sym.label ".LCPI325_1"), (166, .lit 8), (167, .lit 0), (168, .lit 0)] :
          List (Nat × Sym)).lookup j = some v → g' j = v.eval env := fun j v hj => by
        rw [hg', hgv, hj]
        rfl
      have h165 : g' 165 = addrOf ".LCPI325_1" := hv 165 _ rfl
      have h166 : g' 166 = 8#64 := hv 166 _ rfl
      have h167 : g' 167 = 0#64 := hv 167 _ rfl
      have h168 : g' 168 = 0#64 := hv 168 _ rfl
      have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
      have hnil : placedCols a.layout.placements = [] := by
        rw [← pairsUpTo_length, hlen]
        exact pairsUpTo_nil hx0.2.2.2
      refine .done _ (.inr (.inr (.inl ⟨g', edgeB (e := e907) (X := XA σs T sc m0 a 210) (X' := X907 σs T sc m0 a)
        (xs := rsP) (ys := rsC) (dx := []) (ax := alC) (bx := []) h hS8 hRO (cA_rs 210)
        (cA_dirty 210) (cA_alookup 210) (cA_dirtyIn 210) c907b_rs c907b_bounds c907b_aliases hA hb hm hpc
        (fun q hq => by
          simp only [e907, List.mem_singleton] at hq
          rw [hq]
          decide) hok hcov ?_ ?_ (fun _ h => absurd h List.not_mem_nil) ?_⟩)))
      · rw [hpB]
        obtain ⟨⟨⟨-, σ, ⟨hr, hx⟩, -⟩, -⟩, -⟩ := id hA.p
        obtain ⟨-, hkb, -, hgp⟩ := runB_walk h hS8 hRO hA (cA_rs 210) (cA_dirty 210) hB.2.2.2.1 hr (hb σ hx).1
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
        refine ⟨X829.congr ⟨hx.1.1, hx.1.2.1, hx.1.2.2.keep hkb (fun _ h => h) hgp⟩ fun j hj => hlow j (by omega),
          (hlow 171 (by omega)).trans (hx.2.1.trans (hlow 40 (by omega)).symm), ?_⟩
        rw [placedOrder_short (by rw [hnil]; decide), hnil]
        exact ⟨by show (g' 168).toNat = 0; rw [h168]; rfl, Nat.zero_le _, .inl ⟨h167, h166⟩⟩
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

end
end

end ProverAsm.Layout.X64.Build
