module

public import ProverAsm.Layout.X64.Build.S2Chain
public import ProverAsm.Layout.X64.Build.WalkOk

/-!
# `split_stack` (S2), its placements: the steps' kit

The placements' cuts (`S2BCuts`) have the allocations' regions (`rsS2 true true`) and more past them (`rsB xs`): the
placements, the pairs at hand, `.LCPI325_1`, the windows. The extra dirty ranges `dx` lie in blocks handed out along
the fragment (`Blk`), so a walk keeps the runtime (`runB_walk`). An edge (`leafOkB`) drops the born regions the target
does not inherit: their bytes are outer memory or were not data memory at the start (`At2.born`), so the frame need
not cover them (`covL`).

- `leafOkB_cases`: a leaf of `walkOkB` is a stop, an edge to its target or a call of the edge's label;
- `limB_byte`, `runB_walk`: a byte a walk of the placements writes, and the runtime across the walk;
- `edgeB`: an edge between two cuts of the placements;
- `wordsIn`, `wordsIn_bytes`: a leaf's words in a region, the memory's bytes after the walk.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## A walk's leaves -/

/-- **A leaf `leafOkB` accepts**: a stop call, RSP 8 into the frame; an edge to the cut `tgt` gives; or a call of the
label the edge at `A.ret` names, returning there. -/
theorem leafOkB_cases {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkB A tgt lim lf = true) :
    (∃ i, lf.stop = .at i ∧ stopSites.contains i = true ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    (∃ i e, lf.stop = .at i ∧ stopSites.contains i = false ∧ tgt i = some e ∧
      edgeOk2 (σB e lf.S) A e.B (pB (σB e lf.S) [] A e.B) lf.S lim = true ∧
      (covL A (pB (σB e lf.S) [] A e.B) A.dirty).all (covered (σB e lf.S) [] A e.B) = true) ∨
    (∃ l e, (lf.stop = .call l A.ret ∨ lf.stop = .callAt (.label l) A.ret) ∧ tgt A.ret = some e ∧
      e.call = some l ∧
      callOk2 (σB e lf.S) e.res e.resM A e.B (pB (σB e lf.S) (exOf e.res e.resM) A e.B) lf.S lim e.clim [] = true ∧
      (covL A (pB (σB e lf.S) (exOf e.res e.resM) A e.B) (A.dirty ++ e.clim)).all
        (covered (σB e lf.S) (exOf e.res e.resM) A e.B) = true) := by
  rcases lf with ⟨cs, S, stop⟩
  have hcall : ∀ {l r}, callOkB A tgt lim l r S = true → r = A.ret ∧ ∃ e, tgt A.ret = some e ∧ e.call = some l ∧
      callOk2 (σB e S) e.res e.resM A e.B (pB (σB e S) (exOf e.res e.resM) A e.B) S lim e.clim [] = true ∧
      (covL A (pB (σB e S) (exOf e.res e.resM) A e.B) (A.dirty ++ e.clim)).all
        (covered (σB e S) (exOf e.res e.resM) A e.B) = true := fun {l r} h => by
    unfold callOkB at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨e, he, h⟩
    · cases h
  unfold leafOkB at h
  cases stop with
  | «at» i =>
    simp only at h
    split at h
    · rename_i hs
      exact .inl ⟨i, rfl, hs, by simpa using h⟩
    · rename_i hs
      split at h
      · rename_i e he
        simp only [Bool.and_eq_true] at h
        exact .inr (.inl ⟨i, e, rfl, by simpa using hs, he, h.1, h.2⟩)
      · cases h
  | call l r =>
    obtain ⟨rfl, e, he, hl, hok, hcov⟩ := hcall h
    exact .inr (.inr ⟨l, e, .inl rfl, he, hl, hok, hcov⟩)
  | callAt t r =>
    cases t with
    | label l =>
      obtain ⟨rfl, e, he, hl, hok, hcov⟩ := hcall h
      exact .inr (.inr ⟨l, e, .inr rfl, he, hl, hok, hcov⟩)
    | _ => cases h
  | _ => cases h

/-! ## The walks' writes -/

/-- The regions of a cut of the placements: the allocations', then `xs`. -/
theorem rsB_eq (xs : List (Nat × Nat)) : rsB xs = rsD ++ ((rsS2 true true).drop rD ++ xs) := by
  unfold rsB
  rw [rsS2_eq true true, List.append_assoc]
  rfl

theorem rsB_lt (xs : List (Nat × Nat)) {r : Nat} (hr : r < rD + 2) : (rsB xs)[r]? = (rsS2 true true)[r]? := by
  unfold rsB
  exact List.getElem?_append_left (by have : (rsS2 true true).length = rD + 2 := rfl; omega)

/-- A dirty range of a cut of the placements past the allocations', not the `Pool`'s. -/
theorem limB_mem {A : Cut2} {dx : List (Nat × Nat × Nat)} (hAd : A.dirty = dirtyS2 true true ++ dx)
    {t : Nat × Nat × Nat} (ht : t ∈ limS2 A) : t ∈ dirtyB ∨ t = (4, 0, 1) ∨ t = (rD, 0, 864) ∨
      t = (rD + 1, 0, 648) ∨ t ∈ dx := by
  unfold limS2 at ht
  rw [List.mem_filter, hAd] at ht
  obtain ⟨ht, hp⟩ := ht
  rcases List.mem_append.mp ht with ht | ht
  · have : ∀ t ∈ dirtyS2 true true, (t.1 != rPool) = true → t ∈ dirtyB ∨ t = (4, 0, 1) ∨ t = (rD, 0, 864) ∨
        t = (rD + 1, 0, 648) := by decide
    exact (this t ht hp).imp_right fun h => h.imp_right fun h => h.imp_right .inl
  · exact .inr (.inr (.inr (.inr ht)))

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S' : SState}

/-- **A byte a walk of the placements writes**: the frame's, `IN_TASK`'s, an allocated `Vec` buffer's or one of a
block handed out along the fragment that holds the extra dirty ranges. -/
theorem limB_byte (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hA : At2 k m0 8 Out H A P g st)
    {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} (hAr : A.rs = rsB xs)
    (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hb : VecBlks σs T sc m0 true true g σ st.data)
    (hx : ∀ q, InLim (A.envAt k g st.data) dx q → ∃ b, Blk σs T sc m0 b σ st.data ∧ InRange b.1 b.2 q)
    {q : BitVec 64} (hq : InLim (A.envAt k g st.data) (limS2 A) q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      ∃ b, FreshB σs T sc [] σ m0 b st.data ∧ b ∉ gPowBlocks st.data.dmem ∧ InRange b.1 b.2 q := by
  obtain ⟨t, ht, hrest⟩ := hq
  have hq1 : ∀ {t'}, t' = t → InLim (A.envAt k g st.data) [t'] q := fun e => ⟨_, List.mem_singleton.mpr e.symm, by
    subst e; exact hrest⟩
  have hreg : ∀ r < rD + 2, (A.envAt k g st.data).regions[r]? =
      ((rsS2 true true)[r]?).map fun p : Nat × Nat => (g p.1, p.2) := fun r hr => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hAr, rsB_lt xs hr]
  have blk : ∀ {r j n}, r < rD + 2 → (rsS2 true true)[r]? = some (j, n) → Blk σs T sc m0 (g j, n) σ st.data →
      InLim (A.envAt k g st.data) [(r, 0, n)] q →
      ∃ b, FreshB σs T sc [] σ m0 b st.data ∧ b ∉ gPowBlocks st.data.dmem ∧ InRange b.1 b.2 q :=
    fun hr hrs hB hq => ⟨_, hB.1, hB.2, inRange_of_inLim (by rw [hreg _ hr, hrs]; rfl) hB.1.1.2.2.2.1
      (Nat.le_refl _) hq⟩
  rcases limB_mem hAd ht with ht | rfl | rfl | rfl | ht
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap (by decide)
      ⟨t, ht, hrest⟩)
  · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      rw [hreg 4 (by decide), show (rsS2 true true)[4]? = some (56, 1) from rfl, Option.map_some, hg56]
    exact .inr (.inl (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) (hq1 rfl)))
  · exact .inr (.inr (blk (by omega) rfl (hb.1 rfl) (hq1 rfl)))
  · exact .inr (.inr (blk (by omega) rfl (hb.2 rfl) (hq1 rfl)))
  · obtain ⟨b, hB, hin⟩ := hx q ⟨t, ht, hrest⟩
    exact .inr (.inr ⟨b, hB.1, hB.2, hin⟩)

/-- **A walk of the placements** (its writes in `limS2`) keeps `R`, the blocks handed out and `TABLES`' buffers. -/
theorem runB_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) (hA : At2 k m0 8 Out H A P g st)
    {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} (hAr : A.rs = rsB xs)
    (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hr : R σ st.data) (hb : VecBlks σs T sc m0 true true g σ st.data)
    (hx : ∀ q, InLim (A.envAt k g st.data) dx q → ∃ b, Blk σs T sc m0 b σ st.data ∧ InRange b.1 b.2 q)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true) :
    R σ st1.data ∧ KeepsB σs T sc m0 σ σ st.data st1.data ∧ Kept st.data.dmem st1.data.dmem ∧
      gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem := by
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hW := fun q hq => limB_byte h hA hAr hAd hg56 hb hx (q := q) hq
  obtain ⟨hr', hkb⟩ := hRO.walk hr hk hs hW
  exact ⟨hr', hkb, hk, gPow_walk h hS8 (fun _ h => absurd h List.not_mem_nil) hs hW⟩

end

/-! ## The frame across an edge -/

/-- `A`'s ranges whose regions lie in bounds. -/
def dirtyIn (A : Cut2) : Bool := A.dirty.all fun t => decide (t.2.2 ≤ sizeAt A.toCut t.1)

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState}
  {d' : MachineData}

/-- **A byte of a range `covL` leaves out** (a born region the target does not inherit) is outer memory or was not data
memory at the start. -/
theorem born_out (hA : At2 k m0 8 Out H A P g st) (hin : dirtyIn A = true) {t : Nat × Nat × Nat}
    (ht : t ∈ A.dirty) (hb : A.born.contains t.1 = true) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) [t] q) : Out q ∨ Unm m0 q := by
  obtain ⟨t', ht', b, sz, hbr, h1, h2⟩ := hq
  rw [List.mem_singleton] at ht'
  subst ht'
  have hsz : t'.2.2 ≤ sz := by
    have := List.all_eq_true.mp hin t' ht
    rw [decide_eq_true_eq, sizeAt_of (c := A.toCut) (g := g) hbr] at this
    exact this
  have hnw := hA.wf.noWrap _ _ _ hbr
  have hq' : InRange b sz q := by
    rw [inRange_iff hnw]
    omega
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq'
  rcases hA.born t'.1 (List.contains_iff_mem.mp hb) b sz hbr j hj with h | h
  · exact .inl h
  · exact .inr (by unfold Unm; rw [h]; rfl)

/-- **`A`'s ranges across an edge**: each covered by `B`'s dirty ranges, or `covL` leaves it out. -/
theorem covL_spec (hA : At2 k m0 8 Out H A P g st) (hin : dirtyIn A = true) {σ : List (Nat × Sym)}
    {ex : List Nat} (hv : GOk σ ex (A.envAt k g st.data) g') {p : Nat} {l : List (Nat × Nat × Nat)}
    (hl : ∀ t ∈ l, t ∈ A.dirty) (hcov : (covL A p l).all (covered σ ex A B) = true) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) l q) :
    InLim (B.envAt k g' d') B.dirty q ∨ Out q ∨ Unm m0 q := by
  obtain ⟨t, ht, hrest⟩ := hq
  by_cases hc : (decide (t.1 < p) || !A.born.contains t.1) = true
  · exact .inl (covered_spec hv (List.all_eq_true.mp hcov t (List.mem_filter.mpr ⟨ht, hc⟩))
      ⟨t, List.mem_singleton_self _, hrest⟩)
  · have hb : A.born.contains t.1 = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hc
      simpa using hc.2
    exact .inr (born_out hA hin (hl t ht) hb ⟨t, List.mem_singleton_self _, hrest⟩)

end

/-! ## An edge -/

/-- An edge's ghosts are from 93 on, its extra ones so. -/
theorem σB_ge {e : EdgeB} {S : SState} (hx : ∀ q ∈ e.extra S, 93 ≤ q.1) : ∀ q ∈ σB e S, 93 ≤ q.1 := by
  intro q hq
  unfold σB at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hx q hq
  · exact σOfX_ge _ _ _ q (List.mem_filter.mp hq).1

theorem aliasD_lookup (al : List (Sym × Nat × Int)) : (aliasD ++ al).lookup inTaskS = some (4, 0) := by
  simp only [aliasD, List.cons_append, List.lookup]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop} {A : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- Shorthand: at cut `A` of the placements with the facts `X`. -/
abbrev AtB (S : Nat) (σs : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (R : RtState → MachineData → Prop) (A : Cut2) (X : (Nat → BitVec 64) → RtState → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) A
    (PA R X σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st

/-- What a cut of the placements asks of its blocks: the allocated `Vec` buffers, and the extra dirty ranges in
blocks handed out along the fragment. -/
def BlksB (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (env : Env) (dx : List (Nat × Nat × Nat))
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  VecBlks σs T sc m0 true true g σ d ∧ ∀ q, InLim env dx q → ∃ b, Blk σs T sc m0 b σ d ∧ InRange b.1 b.2 q

/-- **An edge between two cuts of the placements**: the target's regions from `pB` on `Fresh2`, its extra aliases and
bounds, `X` to `X'` across the walk. -/
theorem edgeB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {e : EdgeB}
    {xs ys : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} {ax : List (Sym × Nat × Int)}
    {bx : List (Sym × Nat)} (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hin : dirtyIn A = true) (hBr : e.B.rs = rsB ys)
    (hBb : e.B.bounds = boundsD ++ bx) (hBa : e.B.aliases = aliasD ++ ax)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs T sc m0 (A.envAt k g st.data) dx g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + e.B.i))
    (hσ : ∀ q ∈ e.extra S', 93 ≤ q.1)
    (hok : edgeOk2 (σB e S') A e.B (pB (σB e S') [] A e.B) S' (limS2 A) = true)
    (hcov : (covL A (pB (σB e S') [] A e.B) A.dirty).all (covered (σB e S') [] A e.B) = true)
    (hfr : Fresh2 m0 st1.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) e.B
      (gOf (σB e S') (A.envAt k g st.data)) (pB (σB e S') [] A e.B))
    (hax : ∀ q ∈ ax, q.1.eval (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data) =
      (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbx : ∀ q ∈ bx, (q.1.eval (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data)).toNat < q.2)
    (hX : ∀ σ, R σ st1.data → X g σ st.data → KeepsB σs T sc m0 σ σ st.data st1.data →
      Kept st.data.dmem st1.data.dmem → gPowBlocks st1.data.dmem = gPowBlocks st.data.dmem →
      X' (gOf (σB e S') (A.envAt k g st.data)) σ st1.data) :
    AtB (k := k) S σs T pool wp tb sc m0 R e.B X' (gOf (σB e S') (A.envAt k g st.data)) st1 := by
  obtain ⟨⟨⟨hB, -⟩, -⟩, -, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have he : ∀ j < 93, gOf (σB e S') (A.envAt k g st.data) j = g j := fun j hj => gOf_low (σB_ge hσ) _ hj
  have hv : GOk (σB e S') [] (A.envAt k g st.data) (gOf (σB e S') (A.envAt k g st.data)) := fun _ _ => rfl
  have hBr0 : e.B.rs[0]? = some (17, 2896) := by rw [hBr, rsB_lt _ (by decide)]; rfl
  have hBl : e.B.rs[rLcpi0]? = some (87, 16) := by rw [hBr, rsB_lt _ (by decide)]; rfl
  have hal : ∀ q ∈ e.B.aliases, q.1.eval (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data) =
      (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact aliasD_at hA (by rw [hAr]; exact rsB_eq xs) hAa (by rw [hBr]; exact rsB_eq ys)
        (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _ q hq
    · exact hax q hq
  have hbd : ∀ q ∈ e.B.bounds,
      (q.1.eval (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data)).toNat < q.2 := by
    intro q hq
    rw [hBb] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact boundsD_at (B := { e.B with bounds := boundsD }) h hA hBr0 hBl rfl (he 17 (by omega))
        ((he 87 (by omega)).trans h87) st1.data q hq
    · exact hbx q hq
  have hc : ∀ q, InLim (A.envAt k g st.data) (A.dirty ++ limS2 A) q ∨ False →
      InLim (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data) e.B.dirty q ∨
        (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q ∨ Unm m0 q) := by
    intro q hq
    rcases hq with hq | hq
    · have hq' : InLim (A.envAt k g st.data) A.dirty q := by
        rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
        · exact hq
        · exact ⟨t, (List.mem_filter.mp ht).1, hr⟩
      exact covL_spec hA hin hv (fun _ h => h) hcov hq'
    · exact hq.elim
  have hP : PA R X' σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0 (gOf (σB e S') (A.envAt k g st.data))
      st1.data :=
    PR.step hA.p (fun j hj => he j (by omega)) hm.df (hm.kept_ro hA.wf) fun σ ⟨hr, hx⟩ => by
      have hbx := hb σ hx
      obtain ⟨hr', hkb, hk, hgp⟩ := runB_walk h hS8 hRO hA hAr hAd hg56 hr hbx.1 hbx.2 hm
        (writes_of_edgeOk2' hok)
      exact ⟨hr', hX σ hr' hx hkb hk hgp⟩
  have hn := hA.next (H' := fun _ a => OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a ∨ Unm m0 a)
    hm hpc hok hfr hal hbd hc hP
  refine ⟨hn.pc, hn.fixed, hn.wf, hn.m, hn.kept, hn.frame.mono fun a ha => ?_, hn.outer, hn.born, hn.p⟩
  rcases ha with h1 | (h1 | h1) | h1 | h1
  · exact .inl h1
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))

end

/-! ## A leaf's words -/

/-- The leaf `S` holds the word `v` at `off` of region `r`, its `8` bytes each. -/
def wordsIn (S : SState) (r off : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i => findWrite r (off + i) (S.mem ++ S.known) == some (v, i)

theorem wordsIn_bytes [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r off : Nat} {v : Sym} (h : wordsIn S r off v = true) {b : BitVec 64} {n : Nat}
    (hr : env.regions[r]? = some (b, n)) (hn : off + 8 ≤ n) :
    ∀ i < 8, d.dmem.get? (b + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf (v.eval env) i) := by
  intro i hi
  rw [hm.withKnownMemory.mem r b n hr (off + i) (by omega)]
  unfold memByte
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [beq_iff_eq] at this
  rw [this]

end

end ProverAsm.Layout.X64.Build
