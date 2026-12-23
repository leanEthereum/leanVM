module

public import ProverAsm.Layout.X64.Build.S2Step
public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2): the steps' kit

S2's cuts from `c574` on have the dispatch's regions and, once allocated, the output words' `Vec` buffer (region
`rD`, ghost 98) and the input words' (region `rD + 1`, ghost 99) (`rsS2`). A walk writes its cut's dirty ranges but
the `Pool`'s (`limS2`): the frame, `IN_TASK` and those two blocks, each handed out along the fragment and none of
`TABLES`' buffers (`Blk`), so the runtime along the fragment keeps across it (`runS2_walk`).

- `Blk`, `Blks`: a block handed out along the fragment, none of `TABLES`' buffers; a list of them pairwise apart, a
  block of no byte free;
- `σOfX_ge`: an edge's ghosts are from 93 on, so the dispatch's (below 88) and S1's stay;
- `leafOkS_cases`: a leaf of `walkOkS` is a stop, an edge to its target or `malloc`'s call;
- `edgeS2`: an edge between two cuts of S2;
- `mallocS2`: `malloc`'s call, its result null or a new block apart from every live one (`Blks.snoc`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## Blocks -/

section
variable [Kraken.Labels]

/-- **A block handed out along the fragment** (`FreshB`, no block given back) that is none of `TABLES`' buffers. -/
def Blk (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (x : BitVec 64 × Nat) (σ : RtState)
    (d : MachineData) : Prop :=
  FreshB σs T sc [] σ m0 x d ∧ x ∉ gPowBlocks d.dmem

/-- **Blocks pairwise apart**, each of some byte handed out along the fragment (`Blk`). -/
def Blks (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (L : List (BitVec 64 × Nat)) (σ : RtState)
    (d : MachineData) : Prop :=
  (∀ x ∈ L, 0 < x.2 → Blk σs T sc m0 x σ d) ∧ L.Pairwise BlockApart

variable {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData}

/-- `Blk` across a step that keeps the blocks handed out and `TABLES`' buffers. -/
theorem Blk.keep {x : BitVec 64 × Nat} {σ σ' : RtState} {d d' : MachineData} (hb : Blk σs T sc m0 x σ d)
    (hkb : KeepsB σs T sc m0 σ σ' d d') (hl : x ∈ σ'.live) (hg : gPowBlocks d'.dmem = gPowBlocks d.dmem) :
    Blk σs T sc m0 x σ' d' :=
  ⟨hkb _ _ hb.1 hl, by rw [hg]; exact hb.2⟩

/-- `Blks` across a step that keeps the live blocks, the blocks handed out and `TABLES`' buffers. -/
theorem Blks.keep {L : List (BitVec 64 × Nat)} {σ σ' : RtState} {d d' : MachineData} (hb : Blks σs T sc m0 L σ d)
    (hkb : KeepsB σs T sc m0 σ σ' d d') (hl : ∀ y ∈ σ.live, y ∈ σ'.live)
    (hg : gPowBlocks d'.dmem = gPowBlocks d.dmem) : Blks σs T sc m0 L σ' d' :=
  ⟨fun x hx hp => (hb.1 x hx hp).keep hkb (hl _ (hb.1 x hx hp).1.1.1) hg, hb.2⟩

/-- **A new live block** apart from every other live one: `Blks` grows by it. -/
theorem Blks.snoc {L : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData} (hb : Blks σs T sc m0 L σ d)
    (hla : LiveApart σ d.dmem) {x : BitVec 64 × Nat} (hx : Blk σs T sc m0 x σ d)
    (hne : ∀ y ∈ L, 0 < y.2 → y ≠ x) : Blks σs T sc m0 (L ++ [x]) σ d := by
  refine ⟨fun y hy hp => (List.mem_append.mp hy).elim (fun hy => hb.1 y hy hp) fun hy => ?_, ?_⟩
  · rw [List.mem_singleton.mp hy]
    exact hx
  · refine List.pairwise_append.mpr ⟨hb.2, List.pairwise_singleton _ _, fun y hy z hz q h1 h2 => ?_⟩
    rw [List.mem_singleton.mp hz] at h2
    have hp : 0 < y.2 := by
      obtain ⟨j, hj, -⟩ := inRange_eq h1
      omega
    exact live_apart hla (hb.1 y hy hp).1.1.1 hx.1.1.1 (hne y hy hp) h1 h2

end

/-! ## The ghosts of an edge -/

/-- `σOfX`'s fold keeps entries of its list. -/
theorem mem_of_dedup {l : List (Nat × Sym)} {q : Nat × Sym}
    (h : q ∈ l.foldr (fun p acc => if acc.any (·.1 == p.1) then acc else p :: acc) []) : q ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [List.foldr_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- **An edge's ghosts are from 93 on.** -/
theorem σOfX_ge (ex : List Nat) (B : Cut2) (S : SState) : ∀ q ∈ σOfX ex B S, 93 ≤ q.1 := by
  intro q hq
  have hq' := mem_of_dedup hq
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hq'
  rcases hq' with (⟨x, -, hx⟩ | ⟨x, -, hx⟩) | ⟨x, -, hx⟩
  · split at hx
    · split at hx
      · rename_i hj
        cases h : S.reg x.1 with
        | none => rw [h] at hx; cases hx
        | some v =>
          rw [h] at hx
          simp only [Option.bind_some] at hx
          split at hx
          · cases hx
          · cases hx
            exact hj.1
      · cases hx
    · split at hx
      · split at hx
        · rename_i hj
          cases h : S.reg x.1 with
          | none => rw [h] at hx; cases hx
          | some v =>
            rw [h] at hx
            simp only [Option.bind_some] at hx
            split at hx
            · cases hx
            · cases hx
              exact hj.1
        · cases hx
      · cases hx
    · cases hx
  · split at hx
    · obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hx
      split at hy
      · split at hy
        · rename_i hj
          cases hy
          exact hj.1
        · cases hy
      · cases hy
    · cases hx
  · split at hx
    · split at hx
      · rename_i hj
        split at hx
        · split at hx
          · cases hx
          · cases hx
            exact hj.1
        · cases hx
      · cases hx
    · cases hx

/-! ## A walk's leaves -/

/-- **A leaf `leafOkS` accepts**: a stop call, RSP 8 into the frame; an edge to the cut `tgt` gives; or `malloc`'s
call returning to `A.ret`, the cut there. -/
theorem leafOkS_cases {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkS A tgt res lim lf = true) :
    (∃ i, lf.stop = .at i ∧ stopSites.contains i = true ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    (∃ i B, lf.stop = .at i ∧ stopSites.contains i = false ∧ tgt i = some B ∧
      edgeOk2 (σOfX [] B lf.S) A B (pOf A B) lf.S lim = true ∧
      (A.dirty ++ lim).all (covered (σOfX [] B lf.S) [] A B) = true) ∨
    (∃ B, lf.stop = .call "malloc" A.ret ∧ tgt A.ret = some B ∧
      callOk2 (σOfX [res] B lf.S) [(.rax, res)] [] A B (pOf A B) lf.S lim [] [] = true ∧
      (A.dirty ++ lim).all (covered (σOfX [res] B lf.S) [res] A B) = true) := by
  rcases lf with ⟨cs, S, stop⟩
  unfold leafOkS at h
  cases stop with
  | «at» i =>
    simp only at h
    split at h
    · rename_i hs
      exact .inl ⟨i, rfl, hs, by simpa using h⟩
    · rename_i hs
      split at h
      · rename_i B hB
        simp only [Bool.and_eq_true] at h
        exact .inr (.inl ⟨i, B, rfl, by simpa using hs, hB, h.1, h.2⟩)
      · cases h
  | call l r =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · rename_i B hB
      simp only [Bool.and_eq_true] at h
      exact .inr (.inr ⟨B, rfl, hB, h.1, h.2⟩)
    · cases h
  | _ => cases h

/-! ## The walks' writes -/

/-- `split_stack`'s walks' writes from a cut of the allocations: the frame, `IN_TASK`, the output and input words'
`Vec` buffers when allocated. -/
theorem limS2_eq (A : Cut2) {o i : Bool} (hAd : A.dirty = dirtyS2 o i) :
    limS2 A = dirtyB ++ [(4, 0, 1)] ++ (if o then [(rD, 0, 864)] else []) ++ (if i then [(rD + 1, 0, 648)] else []) := by
  unfold limS2
  rw [hAd]
  cases o <;> cases i <;> rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S' : SState}

/-- The allocated `Vec` buffers of a cut of the allocations: blocks handed out along the fragment, none of `TABLES`'
buffers. -/
def VecBlks (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (o i : Bool) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  (o = true → Blk σs T sc m0 (g 98, 864) σ d) ∧ (i = true → Blk σs T sc m0 (g 99, 648) σ d)

/-- **A byte a walk of S2 writes** (`limS2`): the frame's, `IN_TASK`'s, or an allocated `Vec` buffer's. -/
theorem limS2_byte (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hA : At2 k m0 8 Out H A P g st)
    {o i : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hb : VecBlks σs T sc m0 o i g σ st.data) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) (limS2 A) q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      ∃ b, FreshB σs T sc [] σ m0 b st.data ∧ b ∉ gPowBlocks st.data.dmem ∧ InRange b.1 b.2 q := by
  rw [limS2_eq A hAd] at hq
  have hreg : ∀ r : Nat, (A.envAt k g st.data).regions[r]? =
      ((rsS2 o i)[r]?).map fun p : Nat × Nat => (g p.1, p.2) := fun r => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hAr]
  have blk : ∀ {r j n}, (A.envAt k g st.data).regions[r]? = some (g j, n) → Blk σs T sc m0 (g j, n) σ st.data →
      InLim (A.envAt k g st.data) [(r, 0, n)] q →
      ∃ b, FreshB σs T sc [] σ m0 b st.data ∧ b ∉ gPowBlocks st.data.dmem ∧ InRange b.1 b.2 q :=
    fun hr hB hq => ⟨_, hB.1, hB.2, inRange_of_inLim hr hB.1.1.2.2.2.1 (Nat.le_refl _) hq⟩
  have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
    rw [hreg, show (rsS2 o i)[4]? = some (56, 1) by cases o <;> cases i <;> rfl, Option.map_some, hg56]
  have base : InLim (A.envAt k g st.data) (dirtyB ++ [(4, 0, 1)]) q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun hq =>
    (inLim_append.mp hq).imp
      (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; cases o <;> cases i <;> rfl) _) h.frame.noWrap
        (by decide))
      (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _))
  cases o <;> cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hq
  · exact (base hq).imp_right .inl
  · rcases inLim_append.mp hq with hq | ⟨_, hm, _, _, hb', -⟩
    · exact (base hq).imp_right .inl
    · rw [List.mem_singleton.mp hm, hreg] at hb'
      cases hb'
  · rcases inLim_append.mp hq with hq | hq
    · exact (base hq).imp_right .inl
    · exact .inr (.inr (blk (by rw [hreg]; rfl) (hb.1 rfl) hq))
  · rcases inLim_append.mp hq with hq | hq
    · rcases inLim_append.mp hq with hq | hq
      · exact (base hq).imp_right .inl
      · exact .inr (.inr (blk (by rw [hreg]; rfl) (hb.1 rfl) hq))
    · exact .inr (.inr (blk (by rw [hreg]; rfl) (hb.2 rfl) hq))

/-- **A walk of S2** (its writes in `limS2`) keeps `R`, the blocks handed out and `TABLES`' buffers. -/
theorem runS2_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) (hA : At2 k m0 8 Out H A P g st)
    {o i : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hr : R σ st.data) (hb : VecBlks σs T sc m0 o i g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true) :
    R σ st1.data ∧ KeepsB σs T sc m0 σ σ st.data st1.data ∧ Kept st.data.dmem st1.data.dmem ∧
      gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem := by
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hW := fun q hq => limS2_byte h hA hAr hAd hg56 hb (q := q) hq
  obtain ⟨hr', hkb⟩ := hRO.walk hr hk hs hW
  exact ⟨hr', hkb, hk, gPow_walk h hS8 (fun _ h => absurd h List.not_mem_nil) hs hW⟩

/-- **A byte of a cut of S2's regions** is none of the runtime's at a state `R` holds of whose live blocks are
apart, and off the callees' stack. -/
theorem rsS2_off (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) (hA : At2 k m0 8 Out H A P g st)
    {o i : Bool} (hAr : A.rs = rsS2 o i) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {σ : RtState} {d : MachineData} (hr : R σ d)
    (hla : LiveApart σ d.dmem) (hb : VecBlks σs T sc m0 o i g σ d)
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {j : Nat}
    (hj : j < n) :
    ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 j) := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  have fresh : ∀ {x : BitVec 64 × Nat}, Blk σs T sc m0 x σ d → b = x.1 → n = x.2 →
      ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 j) := by
    rintro x hf rfl rfl
    exact ⟨hla.1 _ hf.1.1.1 j hj, (fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hf.1 (inR _ hj)).1⟩
  rcases (show r < rD ∨ r = rD ∨ r = rD + 1 ∨ rD + 2 ≤ r by omega) with hlt | rfl | rfl | hlt
  · exact rsD_off h hS8 hRO hA (rest := (rsS2 o i).drop rD) (by rw [hAr]; cases o <;> cases i <;> rfl) hAl hg h83
      h87 hr hlt hrb hj
  · cases o
    · rw [show (rsS2 false i)[rD]? = if i then some (99, 648) else none by cases i <;> rfl] at hrb'
      cases i
      · cases hrb'
      · simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
        obtain ⟨rfl, rfl⟩ := hrb'
        exact fresh (hb.2 rfl) rfl rfl
    · rw [show (rsS2 true i)[rD]? = some (98, 864) by cases i <;> rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact fresh (hb.1 rfl) rfl rfl
  · cases o <;> cases i
    · cases hrb'
    · cases hrb'
    · cases hrb'
    · simp only [show (rsS2 true true)[rD + 1]? = some (99, 648) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hrb'
      obtain ⟨rfl, rfl⟩ := hrb'
      exact fresh (hb.2 rfl) rfl rfl
  · have hlen : (rsS2 o i).length ≤ rD + 2 := by cases o <;> cases i <;> decide
    rw [List.getElem?_eq_none (by omega)] at hrb'
    cases hrb'

omit [Host] in
/-- `KeepsB` across two steps. -/
theorem KeepsB.trans {σ σ' σ'' : RtState} {d d' d'' : MachineData} (h1 : KeepsB σs T sc m0 σ σ' d d')
    (h2 : KeepsB σs T sc m0 σ' σ'' d' d'') (hl : ∀ b ∈ σ.live, b ∈ σ'.live) : KeepsB σs T sc m0 σ σ'' d d'' :=
  fun tk b hf hb => h2 tk b (h1 tk b hf (hl _ hf.1.1)) hb

/-- `VecBlks` across a step that keeps the live blocks, the blocks handed out and `TABLES`' buffers. -/
theorem VecBlks.keep {o i : Bool} {σ σ' : RtState} {d d' : MachineData} (hb : VecBlks σs T sc m0 o i g σ d)
    (hkb : KeepsB σs T sc m0 σ σ' d d') (hl : ∀ y ∈ σ.live, y ∈ σ'.live)
    (hg : gPowBlocks d'.dmem = gPowBlocks d.dmem) : VecBlks σs T sc m0 o i g σ' d' :=
  ⟨fun ho => (hb.1 ho).keep hkb (hl _ (hb.1 ho).1.1.1) hg, fun hi => (hb.2 hi).keep hkb (hl _ (hb.2 hi).1.1.1) hg⟩

omit [Host] in
theorem rsS2_0 (o i : Bool) : (rsS2 o i)[0]? = some (17, 2896) := by cases o <;> cases i <;> rfl

omit [Host] in
theorem rsS2_lcpi (o i : Bool) : (rsS2 o i)[rLcpi0]? = some (87, 16) := by cases o <;> cases i <;> rfl

omit [Host] in
theorem rsS2_eq (o i : Bool) : rsS2 o i = rsD ++ (rsS2 o i).drop rD := by cases o <;> cases i <;> rfl

/-- **An edge between two cuts of S2**: the target's regions past the source's `Fresh2`, `X` to `X'` across the
walk. -/
theorem edgeS2 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {B : Cut2}
    {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hAa : A.aliases = aliasD)
    (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A
      (PA R X σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st)
    (hb : ∀ σ, X g σ st.data → VecBlks σs T sc m0 o i g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 (σOfX [] B S') A B (pOf A B) S' (limS2 A) = true)
    (hcov : (A.dirty ++ limS2 A).all (covered (σOfX [] B S') [] A B) = true)
    (hfr : Fresh2 m0 st1.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) B
      (gOf (σOfX [] B S') (A.envAt k g st.data)) (pOf A B))
    (hX : ∀ σ, R σ st1.data → X g σ st.data → KeepsB σs T sc m0 σ σ st.data st1.data →
      Kept st.data.dmem st1.data.dmem → gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem →
      X' (gOf (σOfX [] B S') (A.envAt k g st.data)) σ st1.data) :
    At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) B
      (PA R X' σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) (gOf (σOfX [] B S') (A.envAt k g st.data))
      st1 := by
  obtain ⟨⟨⟨hB, -⟩, -⟩, -, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have he : ∀ j < 93, gOf (σOfX [] B S') (A.envAt k g st.data) j = g j :=
    fun j hj => gOf_low (σOfX_ge _ _ _) _ hj
  refine At2.next (H' := fun _ _ => False) hA hm hpc hok hfr ?_
    (boundsD_at h hA (by rw [hBr]; exact rsS2_0 _ _) (by rw [hBr]; exact rsS2_lcpi _ _) hBb (he 17 (by omega))
      ((he 87 (by omega)).trans h87) _)
    (fun q hq => .inl (hq.elim (fun hq => covered_all (fun _ _ => rfl) hcov hq) False.elim)) ?_
  · rw [hBa]
    exact aliasD_at hA (by rw [hAr]; exact rsS2_eq _ _) (by rw [hAa]; rfl) (by rw [hBr]; exact rsS2_eq _ _)
      (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _
  · exact PR.step hA.p (fun j hj => he j (by omega)) hm.df (hm.kept_ro hA.wf) fun σ ⟨hr, hx⟩ => by
      obtain ⟨hr', hkb, hk, hgp⟩ := runS2_walk h hS8 hRO hA hAr hAd hg56 hr (hb σ hx) hm (writes_of_edgeOk2' hok)
      exact ⟨hr', hX σ hr' hx hkb hk hgp⟩

omit [Host] in
/-- **A new block `malloc` hands out** is none of the live blocks before it. -/
theorem handed_new {Sr : Nat} {σ σ' : RtState} {d d' : MachineData} (hla : LiveApart σ d.dmem)
    {b : BitVec 64 × Nat} (hH : Handed Sr σ σ' (fun _ => False) d d' b.1 b.2) (hpos : 0 < b.2) : b ∉ σ.live := by
  intro hb
  rcases (hH.2.2 0 hpos).1 with ho | hu | hf
  · exact hla.1 b hb 0 hpos ho
  · have := (hla.2.2 b hb).1 0 hpos
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact hf

/-- **`malloc`'s call from a cut of S2**, of `n > 0` bytes, returning at `B` (`A.ret`) with the result ghost `res`:
null, or a block of `n` bytes handed out along the fragment, none of `TABLES`' buffers, and not live before. -/
theorem mallocS2 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {B : Cut2}
    {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hAl : A.labels = labs1)
    (hAa : A.aliases = aliasD) (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD)
    (hBi : B.i = A.ret) (hlen : B.rs.length ≤ A.rs.length) {res : Nat} (hres : 93 ≤ res)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A
      (PA R X σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st)
    (hb : ∀ σ, X g σ st.data → VecBlks σs T sc m0 o i g σ st.data) {lf : Leaf}
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n)
    (hok : callOk2 (σOfX [res] B lf.S) [(.rax, res)] [] A B (pOf A B) lf.S (limS2 A) [] [] = true)
    (hcov : (A.dirty ++ limS2 A).all (covered (σOfX [res] B lf.S) [res] A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data → R σ' st2.data →
      KeepsB σs T sc m0 σ σ' st.data st2.data → gPowBlocks st2.data.dmem = gPowBlocks st.data.dmem →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      (reg st2.data .rax = 0 ∨ (Blk σs T sc m0 (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax, n) ∉ σ.live)) →
      X' (gC (σOfX [res] B lf.S) [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) B (PA R X' σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st1 := by
  obtain ⟨⟨⟨hB, σ, ⟨hr, hx⟩, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : A.rs[0]? = some (17, 2896) := by rw [hAr]; exact rsS2_0 _ _
  have hstk := h.rtPre.1
  have hw := writes_of_callOk2 hok
  obtain ⟨hr1, hkb1, hk, hgp1⟩ := runS2_walk h hS8 hRO hA hAr hAd hg56 hr (hb σ hx) hm hw
  have hb1 := (hb σ hx).keep hkb1 (fun _ h => h) hgp1
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm hrsp
  have hpre := hRO.pre hr1 hk0 hrsp1 hSr
  have hla1 : LiveApart σ st1.data.dmem := hpre.2.2.1
  refine (At2.call (B := B) (σ := σOfX [res] B lf.S) (res := [(.rax, res)]) (resM := []) (p := pOf A B)
      (lim := limS2 A) (clim := []) (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) (H' := fun _ _ => False)
      (P' := PA R X' σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm hpc (hmal σ) ⟨hpre, by rw [hrdi]; exact hn, hm.df.trans hB.1⟩ hBi hok fun st2 hq => ?_).mono
      fun _ h => ⟨_, h⟩
  obtain ⟨⟨σ', hpost, hres'⟩, hdf2⟩ := hq
  have he : ∀ j < 93, gC (σOfX [res] B lf.S) [(.rax, res)] [] (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => (gC_gok _ _ _ _ st2.data j (by simp [exOf]; omega)).trans (gOf_low (σOfX_ge _ _ _) _ hj)
  have hkl : KeepsLive σ σ' := fun b hb => by
    rcases hres' with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl] <;> simp [hb]
  have hng : NoGift σ σ' st1.data := fun q hq =>
    (hpost.2.2.2.2.1 q hq).imp_right fun h => h.resolve_right id
  have hG : ∀ q, (fun _ => False) q → Fragment.InFrag m0 2888 q := fun _ h => h.elim
  have hrdi' : (reg st1.data .rdi).toNat = n := hrdi
  refine ⟨CallEff.of_rtpost_in hpost hk0
      (fun _ ha => (hRO.own hr1 ha).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm)
      (fun _ ha => .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSr hrsp1 ha).1)) (fun _ h => h.elim)
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by unfold pOf; omega), ?_, ?_, fun q hq => .inl ?_, ?_⟩
  · obtain ⟨ho, hbel⟩ := rsS2_off h hS8 hRO hA hAr hAl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hrb hi
    exact hh.elim ho fun hs => hbel (Fragment.callee_scratch hstk hSr hrsp1 hs).1
  · rw [hBa]
    exact aliasD_at hA (by rw [hAr]; exact rsS2_eq _ _) (by rw [hAa]; rfl) (by rw [hBr]; exact rsS2_eq _ _)
      (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _
  · exact boundsD_at h hA (by rw [hBr]; exact rsS2_0 _ _) (by rw [hBr]; exact rsS2_lcpi _ _) hBb
      (he 17 (by omega)) ((he 87 (by omega)).trans h87) _
  · rcases hq with hq | hq
    · exact covered_all (gC_gok _ _ _ _ st2.data) hcov (by rwa [List.append_nil] at hq)
    · exact hq.elim
  · have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Handed Sr σ σ' (fun _ => False) st1.data st2.data b.1 b.2 :=
      fun b hb hnb => by
        rcases hres' with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
        · rw [hl] at hb
          exact absurd hb hnb
        · rw [hl] at hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hH
          · exact absurd hb hnb
    obtain ⟨hR', hkb2⟩ := hRO.call hSr hr1 hk0 hrsp1 hpost hng hkl hnew hG
    have hgp2 := gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hrsp1 hpost (fun _ h => h.elim)
    refine PR.move hA.p (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm) ⟨hR', hX σ σ' st2 hx hR'
      (hkb1.trans hkb2 fun _ h => h) (hgp2.trans hgp1) hpost.2.2.1 hkl ?_⟩
      (hbuf.imp id fun hf => hf.keep (hkl _ hf.1) (hk.trans hpost.1.2))
    rcases hres' with ⟨h0, -⟩ | ⟨-, hH, -, hl⟩
    · exact .inl h0
    · rw [hrdi'] at hH
      have hmem : (reg st2.data .rax, n) ∈ σ'.live := by rw [hl, hrdi']; exact List.mem_cons_self
      exact .inr ⟨⟨hRO.handed hSr hr1 hk0 hrsp1 hpost hH hmem hn hG,
        handed_notGPow h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hk0 hrsp1 hpost
          (fun _ h => h.elim) hH hn⟩, handed_new hla1 hH hn⟩

end

end

end ProverAsm.Layout.X64.Build
