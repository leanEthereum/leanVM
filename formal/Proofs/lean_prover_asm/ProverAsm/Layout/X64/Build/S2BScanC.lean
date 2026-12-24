module

public import ProverAsm.Layout.X64.Build.S2BScanB
public import ProverAsm.Bus.X64.Kit

/-!
# `split_stack` (S2), its placements' scan: the first pair

At `cM1 k` `malloc` returned the pairs' first block (ghost 166): not null, on to `cM1b k` (`XM1b`), where the block
is region `rD + 3`; there the pair `(k, p)` is written and the scan goes on at `cB (k + 1)` with one pair (`XB`).

- `fresh2_newB`: a new block, a born region of a cut of the placements, is `Fresh2`;
- `XM1b`, `cM1_step`: the first block not null;
- `XB`, `cM1b_step`: the first pair written, on to `cB (k + 1)`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **At `cM1b k`**: placement `k` the first stacked one, its words at ghosts 169 and 170, the pairs' first block
(ghost 166, `96` bytes) new, apart from the allocations' blocks, not `g_powers`' buffer. -/
def XM1b (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ k < 210 ∧ (∀ i < k, a.layout.placements.getD i none = none) ∧
    (∃ p, a.layout.placements.getD k none = some p ∧ g 169 = BitVec.ofNat 64 p.variableCount ∧
      g 170 = BitVec.ofNat 64 p.index) ∧
    Blks σs T sc m0 (LU a g 27 ++ [(g 166, 96)]) σ d ∧ (g 26 = 0 ∨ (g 166, 96) ≠ (g 22, 8 * (g 26).toNat))

/-- **At the scan's head after the first stacked placement** (`cB k`): the pairs the placed columns among the
first `k`, at least one, in a block (`PairsB`). -/
def XB (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ k ≤ 210 ∧
    (g 168).toNat = (pairsUpTo a.layout.placements k).length ∧
    (pairsUpTo a.layout.placements k).length ≤ (g 167).toNat ∧ 0 < (pairsUpTo a.layout.placements k).length ∧
    PairsB σs T sc m0 a (pairsUpTo a.layout.placements k) g σ d

/-- `X829` across a step that keeps the blocks handed out and `TABLES`' buffers. -/
theorem X829.keep {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
    {g : Nat → BitVec 64} {σ σ' : RtState} {d d' : MachineData} (hx : X829 σs T sc m0 a g σ d)
    (hkb : KeepsB σs T sc m0 σ σ' d d') (hl : ∀ y ∈ σ.live, y ∈ σ'.live)
    (hg : gPowBlocks d'.dmem = gPowBlocks d.dmem) : X829 σs T sc m0 a g σ' d' :=
  ⟨hx.1, hx.2.1, hx.2.2.keep hkb hl hg⟩

/-- **A `usize` a leaf wrote** in region `r` at `o`: the memory after the walk holds it. -/
theorem usize_of_words {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r o : Nat} {v : Sym}
    (hw : wordsIn S r o v = true) {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n)) (hn : o + 8 ≤ n)
    {x : Nat} (hv : (v.eval env).toNat = x) : UsizeAt d.dmem (off b o) x := by
  rw [← hv]
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => ?_
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact wordsIn_bytes hm hw hr hn i hi

/-- `zeroC j` false: ghost `j` is not `0`. -/
theorem zeroC_false {env : Env} {j : Nat} (h : (zeroC j).eval env = false) : env.vars j ≠ 0 := by
  have : (nullC j).not.eval env = true := by
    show (!(nullC j).eval env) = true
    rw [show (nullC j).eval env = (zeroC j).eval env from rfl, h]
    rfl
  exact ne_zero_of this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **A new block, a born region `p` of a cut** (its last), is `Fresh2`: each other region's bytes none of the
start's runtime's, data memory at the start and on no scratch's line, or a live block apart from it. -/
theorem fresh2_newB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) {x : BitVec 64 × Nat}
    (hb : (B.regions g')[p]? = some x) {σ : RtState} {d : MachineData} (hf : FreshB σs T sc [] σ m0 x d)
    (hla : LiveApart σ d.dmem)
    (hreg : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) →
      (0 < n2 ∧ ∀ j < n2, ¬ σs.own (b2 + BitVec.ofNat 64 j) ∧ (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome ∧
        ∀ y ∈ sc.blocks T, ¬ InRange y.1 y.2 (b2 + BitVec.ofNat 64 j)) ∨
      ((b2, n2) ∈ σ.live ∧ (b2, n2) ≠ x)) :
    Fresh2 m0 d (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) B g' p := by
  obtain ⟨⟨hl, -, hmap, hnw, hsrc⟩, hpos, -⟩ := hf
  refine fresh2_new hlen hborn hb hmap hnw (fun r2 b2 n2 hne hb2 _ => ?_) (fun i hi => ?_)
  · rcases hreg r2 b2 n2 hne hb2 with ⟨hn2, hs⟩ | ⟨hl2, hne2⟩
    · refine Classical.byContradiction fun hap => ?_
      obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
      obtain ⟨ho, hsome, hline⟩ := hs j hj
      rw [← hj'] at ho hsome hline
      rcases hsrc i hi with hown | hu | ⟨y, hy, hin⟩
      · exact ho hown
      · unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at hsome
        cases hsome
      · rw [List.append_nil] at hy
        exact hline y hy hin
    · refine Classical.byContradiction fun hap => ?_
      have hn2 := (hla.2.2 _ hl2).2.2.2.2.1
      obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
      exact live_apart hla hl hl2 (Ne.symm hne2) (inR _ hi) (by rw [hj']; exact inR _ hj)
  · rcases hsrc i hi with hown | hu | hin
    · exact .inl (outB_own h hS8 hown)
    · exact .inr (Option.isNone_iff_eq_none.mp hu)
    · rw [List.append_nil] at hin
      exact .inl (line_outB h (by rwa [List.append_nil]))

/-- What a cut of the placements with no extra dirty range asks of its blocks, from the allocations' (`X829`). -/
theorem X829.blks {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
    {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} {env : Env} (hx : X829 σs T sc m0 a g σ d) :
    BlksB σs T sc m0 env [] g σ d :=
  ⟨⟨fun _ => hx.2.2.1 (g 98, 864) (by simp [LU, LO, L1]) (by simp),
    fun _ => hx.2.2.1 (g 99, 648) (by simp [LU]) (by simp)⟩, fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil⟩

omit [Host] in
theorem cM1_dirty (n : Nat) : (cM1 n).dirty = dirtyS2 true true ++ [] := rfl
omit [Host] in
theorem cM1_dirtyIn (n : Nat) : dirtyIn (cM1 n) = true :=
  (dirtyIn_eq (B := cM1 0) rfl rfl).trans (by decide +kernel)
omit [Host] in
theorem cM1_alookup (n : Nat) : (cM1 n).aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
omit [Host] in
theorem cM1b_rs (n : Nat) : (cM1b n).rs = rsB (rsP ++ [(166, 96)]) := rfl
omit [Host] in
theorem cM1b_bounds (n : Nat) : (cM1b n).bounds = boundsD ++ [] := rfl
omit [Host] in
theorem cM1b_aliases (n : Nat) : (cM1b n).aliases = aliasD ++ [] := rfl
omit [Host] in
theorem cM1b_dirty (n : Nat) : (cM1b n).dirty = dirtyS2 true true ++ [(rD + 3, 0, 96)] := rfl
omit [Host] in
theorem cM1b_dirtyIn (n : Nat) : dirtyIn (cM1b n) = true :=
  (dirtyIn_eq (B := cM1b 0) rfl rfl).trans (by decide +kernel)
omit [Host] in
theorem cM1b_alookup (n : Nat) : (cM1b n).aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
omit [Host] in
theorem cB_rs (n : Nat) : (cB n).rs = rsB rsP := rfl
omit [Host] in
theorem cB_bounds (n : Nat) : (cB n).bounds = boundsD ++ [] := rfl
omit [Host] in
theorem cB_aliases (n : Nat) : (cB n).aliases = aliasD ++ [] := rfl

/-- **The first block not null** (`cM1 n`): to `cM1b n`, the block region `rD + 3`. -/
theorem cM1_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {n : Nat}
    (hw : walkOkBG (cM1 n) (tgtM1 n) (fM1 n) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cM1 n) (XM1 σs T sc m0 a n) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cM1b n) (XM1b σs T sc m0 a n) g st2) ∨ AtStop st2) st := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hb : ∀ σ, XM1 σs T sc m0 a n g σ st.data → BlksB σs T sc m0 ((cM1 n).envAt k g st.data) [] g σ st.data :=
    fun σ hx => X829.blks hx.1
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := rsP) (dx := []) h hS8 hA (cM1_rs n) (cM1_dirty n) hb
  have hlen := h.nPlacements
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  unfold fM1 at hf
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
    obtain ⟨hE, hC⟩ := hf
    unfold edgeTo atI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
    have hne : g 166 ≠ 0 := zeroC_false (cond_of hc hC)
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
      simp only [tgtM1, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := cM1b n }
      have hg' : gOf (σB e lf.S) ((cM1 n).envAt k g st.data) = g := σIs_nil hσ _
      obtain ⟨⟨⟨-, σ, ⟨hr, hx⟩, -⟩, -⟩, -⟩ := id hA.p
      obtain ⟨-, hkb, hk1, hgp⟩ := runB_walk h hS8 hRO hA (cM1_rs n) (cM1_dirty n) hB.2.2.2.1 hr (hb σ hx).1
        (hb σ hx).2 hm (writes_of_edgeOk2' hok)
      have hblk : Blk σs T sc m0 (g 166, 96) σ st1.data ∧ ∀ y ∈ LU a g 27, 0 < y.2 → y ≠ (g 166, 96) := by
        rcases hx.2.2.2.2.2.1 with h0 | ⟨hb1, hn1⟩
        · exact absurd h0 hne
        · exact ⟨hb1.keep hkb hb1.1.1.1 hgp, hn1⟩
      have hla : LiveApart σ st1.data.dmem := LiveApart.keep hx.2.2.2.2.2.2.1 hk1
      have hfr : Fresh2 m0 st1.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (cM1b n)
          (gOf (σB e lf.S) ((cM1 n).envAt k g st.data)) (pB (σB e lf.S) [] (cM1 n) e.B) := by
        rw [hpB, hg']
        refine fresh2_newB h hS8 (B := cM1b n) (p := rD + 3) rfl
          (by show rD + 3 ∈ [rPool, rD, rD + 1] ++ [rD + 3]; decide) (x := (g 166, 96))
          (by rw [Cut.regions_get, cM1b_rs]; rfl) hblk.1.1 hla fun r2 b2 n2 hne2 hb2 => ?_
        have hb2' := hb2
        rw [Cut.regions_get, cM1b_rs] at hb2'
        rcases (show r2 < rD ∨ r2 = rD ∨ r2 = rD + 1 ∨ r2 = rD + 2 ∨ rD + 3 < r2 by omega) with
          hr2 | rfl | rfl | rfl | hr2
        · refine .inl ⟨?_, fun j hj => ?_⟩
          · rw [rsB_lt _ (by omega), rsS2_lt _ _ hr2] at hb2'
            obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb2'
            rw [← (Prod.mk.inj he).2]
            exact (rsD_ok q (List.mem_of_getElem? hq)).2
          · have hrb : ((cM1 n).envAt k g st.data).regions[r2]? = some (b2, n2) := by
              show ((cM1 n).regions g)[r2]? = _
              rw [Cut.regions_get, cM1_rs, rsB_lt _ (by omega)]
              rw [rsB_lt _ (by omega)] at hb2'
              exact hb2'
            obtain ⟨h1, h2, -, h4⟩ := rsD_start h hS8 hA (rest := (rsS2 true true).drop rD ++ rsP)
              (by rw [cM1_rs]; exact rsB_eq rsP) rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h83 h87 hr2 hrb hj
            exact ⟨h1, h2, h4⟩
        · rw [show (rsB (rsP ++ [(166, 96)]))[rD]? = some (98, 864) from rfl, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          have hv := hx.1.2.2.1 (g 98, 864) (by simp [LU, LO, L1]) (by simp)
          exact .inr ⟨hv.1.1.1, hblk.2 _ (by simp [LU, LO, L1]) (by simp)⟩
        · rw [show (rsB (rsP ++ [(166, 96)]))[rD + 1]? = some (99, 648) from rfl, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          have hv := hx.1.2.2.1 (g 99, 648) (by simp [LU]) (by simp)
          exact .inr ⟨hv.1.1.1, hblk.2 _ (by simp [LU]) (by simp)⟩
        · rw [show (rsB (rsP ++ [(166, 96)]))[rD + 2]? = some (171, 5040) from rfl, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          refine .inl ⟨by simp, fun j hj => ?_⟩
          have hq : PlByte a m0 (g 171 + BitVec.ofNat 64 j) := by
            rw [hx.2.1]
            exact hpl0.2.1 _ (by rw [hlen]; exact inR _ hj)
          exact ⟨(h.inputs hq.1).1, hq.2.2, fun y hy hin => (plByte_fixed h hq).2.2.1 ⟨y, hy, hin⟩⟩
        · rw [List.getElem?_eq_none (by show (rsB (rsP ++ [(166, 96)])).length ≤ r2; exact hr2)] at hb2'
          cases hb2'
      refine .done _ (.inl ⟨_, edgeB (e := e) (X := XM1 σs T sc m0 a n) (X' := XM1b σs T sc m0 a n)
        (xs := rsP) (ys := rsP ++ [(166, 96)]) (dx := []) (ax := []) (bx := []) h hS8 hRO (cM1_rs n)
        (cM1_dirty n) (cM1_alookup n) (cM1_dirtyIn n) (cM1b_rs n) (cM1b_bounds n) (cM1b_aliases n) hA hb hm hpc
        (fun _ h => absurd h List.not_mem_nil) hok hcov hfr
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        fun σ' _ hx' hkb' hk' hgp' => ?_⟩)
      rw [hg']
      obtain ⟨hx829, h171, hn, hpr, hpw, hnew, hla', hg22⟩ := hx'
      have hL := hx829.2.2.keep hkb' (fun _ h => h) hgp'
      refine ⟨hx829.keep hkb' (fun _ h => h) hgp', h171, hn, hpr, hpw, ?_, hg22.resolve_left hne⟩
      exact (hnew.keep hkb' (fun _ h => h) hgp').add hL hne (LiveApart.keep hla' hk')
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

/-- What `cM1b n` asks of its blocks: the allocations' `Vec` buffers, and the pairs' first block. -/
theorem XM1b_blks {n : Nat} {g : Nat → BitVec 64} {σ : RtState} {d : MachineData}
    (hx : XM1b σs T sc m0 a n g σ d) :
    BlksB σs T sc m0 ((cM1b n).envAt k g d) [(rD + 3, 0, 96)] g σ d := by
  refine ⟨(X829.blks (env := (cM1b n).envAt k g d) hx.1).1, fun q hq => ?_⟩
  have hb : Blk σs T sc m0 (g 166, 96) σ d := hx.2.2.2.2.2.1.1 _ (by simp) (by simp)
  refine ⟨_, hb, inRange_of_inLim (b := g 166) (n := 96) ?_ hb.1.1.2.2.2.1 (Nat.le_refl _) hq⟩
  show ((cM1b n).regions g)[rD + 3]? = _
  rw [Cut.regions_get, cM1b_rs]
  rfl

omit [Host] in
/-- The placement `n` the start's: its words below `2^64`. -/
theorem pl_lt {d : DataMem} {b : BitVec 64} (hpl : PlAt a m0 b a.layout.placements d) {n : Nat}
    (hn : n < a.layout.placements.length) {p : Placement} (hp : a.layout.placements.getD n none = some p) :
    p.variableCount < 2 ^ 64 ∧ p.index < 2 ^ 64 := by
  have h := hpl.2.2 n hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn] at hp
  simp only [Option.getD_some] at hp
  rw [hp] at h
  exact ⟨h.2.1.1, h.2.2.1⟩

/-- **The first pair** (`cM1b n`): `(n, p)` written in the block, capacity `4`, length `1`, on to `cB (n + 1)`. -/
theorem cM1b_step (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {n : Nat}
    (hw : walkOkBG (cM1b n) (tgtM1b n) (fM1b n) = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cM1b n) (XM1b σs T sc m0 a n) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cB (n + 1)) (XB σs T sc m0 a (n + 1)) g st2) ∨ AtStop st2)
      st := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hb : ∀ σ, XM1b σs T sc m0 a n g σ st.data →
      BlksB σs T sc m0 ((cM1b n).envAt k g st.data) [(rD + 3, 0, 96)] g σ st.data := fun σ hx => XM1b_blks hx
  have hpl0 : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    plAt_now (xs := rsP ++ [(166, 96)]) h hS8 hA (cM1b_rs n) (cM1b_dirty n) hb
  have hlen := h.nPlacements
  obtain ⟨p, hpn, h169, h170⟩ := hx0.2.2.2.2.1
  have hn := hx0.2.2.1
  have hlt := pl_lt hpl0 (by rw [hlen]; exact hn) hpn
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  unfold fM1b at hf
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
      simp only [tgtM1b, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := cB (n + 1) }
      set env := (cM1b n).envAt k g st.data
      set g' := gOf (σB e lf.S) env with hg'
      have hgv := σIs_gOf hσ env
      have hlow : ∀ j, j < 166 ∨ 168 < j → g' j = g j := fun j hj => by
        rw [hg', hgv]
        have h2 : (j == 166) = false := beq_false_of_ne (by omega)
        have h3 : (j == 167) = false := beq_false_of_ne (by omega)
        have h4 : (j == 168) = false := beq_false_of_ne (by omega)
        simp only [List.lookup, h2, h3, h4, Option.getD_none]
        rfl
      have hreg3 : env.regions[rD + 3]? = some (g 166, 96) := by
        show ((cM1b n).regions g)[rD + 3]? = _
        rw [Cut.regions_get, cM1b_rs]
        rfl
      have h166 : g' 166 = g 166 := by
        rw [hg', hgv]
        show env.base (rD + 3) + BitVec.ofInt 64 0 = g 166
        rw [show env.base (rD + 3) = g 166 by unfold Env.base; rw [hreg3]; rfl]
        simp
      have h167 : g' 167 = 4#64 := by rw [hg', hgv]; rfl
      have h168 : g' 168 = 1#64 := by rw [hg', hgv]; rfl
      have hpairs : pairsUpTo a.layout.placements (n + 1) = [(n, p)] := by
        rw [pairsUpTo_succ, pairsUpTo_nil hx0.2.2.2.1, hpn]
        rfl
      unfold pairIn at hpair
      simp only [Bool.and_eq_true] at hpair
      obtain ⟨⟨hw0, hw8⟩, hw16⟩ := hpair
      have hu0 : UsizeAt st1.data.dmem (off (g 166) 0) n :=
        usize_of_words hm hw0 hreg3 (by decide) (by
          show (BitVec.ofNat 64 n).toNat = n
          rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega))
      have hu8 : UsizeAt st1.data.dmem (off (g 166) 8) p.variableCount :=
        usize_of_words hm hw8 hreg3 (by decide) (by
          show (g 169).toNat = _
          rw [h169, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hlt.1)
      have hu16 : UsizeAt st1.data.dmem (off (g 166) 16) p.index :=
        usize_of_words hm hw16 hreg3 (by decide) (by
          show (g 170).toNat = _
          rw [h170, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt hlt.2)
      refine .done _ (.inl ⟨g', edgeB (e := e) (X := XM1b σs T sc m0 a n) (X' := XB σs T sc m0 a (n + 1))
        (xs := rsP ++ [(166, 96)]) (ys := rsP) (dx := [(rD + 3, 0, 96)]) (ax := []) (bx := []) h hS8 hRO
        (cM1b_rs n) (cM1b_dirty n) (cM1b_alookup n) (cM1b_dirtyIn n) (cB_rs (n + 1)) (cB_bounds (n + 1))
        (cB_aliases (n + 1)) hA hb hm hpc (fun _ h => absurd h List.not_mem_nil) hok hcov
        (by rw [hpB]; exact fresh2_none (by rw [cB_rs]; decide))
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
        fun σ _ hx hkb _ hgp => ?_⟩)
      have he : ∀ j < 164, g' j = g j := fun j hj => hlow j (by omega)
      have hLU : LU a g' 27 = LU a g 27 := LU_congr_lt fun i hi => he i (by omega)
      refine ⟨(hx.1.keep hkb (fun _ h => h) hgp).congr he, (hlow 171 (by omega)).trans
        (hx.2.1.trans (hlow 40 (by omega)).symm), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (g' 168).toNat = _
        rw [hpairs, h168]
        rfl
      · show _ ≤ (g' 167).toNat
        rw [hpairs, h167]
        show 1 ≤ 4
        decide
      · rw [hpairs]
        exact Nat.one_pos
      · show Blks σs T sc m0 (LU a g' 27 ++ [(g' 166, 24 * (g' 167).toNat)]) σ st1.data
        rw [hLU, h166, h167]
        exact hx.2.2.2.2.2.1.keep hkb (fun _ h => h) hgp
      · show ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g' 166)
          ((pairsUpTo a.layout.placements (n + 1)).map tri)
        rw [hpairs, h166]
        intro i hi
        have hi0 : i = 0 := by simpa using hi
        subst hi0
        show ProverAsm.Contract.Sort.TripleAt st1.data.dmem (off (g 166) 0) (n, p.variableCount, p.index)
        refine ⟨hu0, ?_, ?_⟩
        · rw [off_off]
          exact hu8
        · rw [off_off]
          exact hu16
      · show 24 * (g' 167).toNat < 2 ^ 63
        rw [h167]
        decide
      · show g' 26 = 0 ∨ (g' 166, 24 * (g' 167).toNat) ≠ (g' 22, 8 * (g' 26).toNat)
        rw [h166, h167, hlow 22 (by omega), hlow 26 (by omega)]
        exact hx.2.2.2.2.2.2
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

end

end

end ProverAsm.Layout.X64.Build
