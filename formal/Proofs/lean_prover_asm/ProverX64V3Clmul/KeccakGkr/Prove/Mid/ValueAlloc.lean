module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueAllocWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSteps
public import ProverX64V3Clmul.Runtime.Publish
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away

/-!
# `AtInstance::value`'s dispatch: `TOPOLOGY`'s region and `posix_memalign`'s slot (x86-64)

`At2.next` adds regions but inherits only labels, so a label region joins a cut in two moves: the
edge adds the region (`c1272T0`), then `At2.relabel` adds its label and its known words.

- `topo_shared`, `topo_notOut`: `TOPOLOGY`'s bytes are the dispatch's shared bytes, no outer memory;
- `fresh_topo`: the two regions are new regions of `c1272T0` (`Fresh2`);
- `At2.relabel`: a cut's labels and words, other ones that hold;
- `c1272T_step`: from `c1272` to `c1272T`, the machine unchanged.

`ValueAllocWalks` has the next walk (`w1272`) and the checks of its `posix_memalign` leaf against
`c1309`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

/-! ## Other labels at a cut -/

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Other labels and words at a cut**, when they hold. -/
theorem At2.relabel (hA : At2 k m0 fsz Out H A P g st) {labs : List (Label × Nat)}
    {ws : List Write}
    (hl : ∀ l r, labs.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec)
    (hk : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with labels := labs, words := ws } P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with labels := hl, known := fun w hw i hi ↦ hk w hw i hi },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

end

/-! ## `TOPOLOGY`'s bytes -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem topo_statics [Kraken.Labels] {i : Nat} (hi : i < ProverX64V3Clmul.Runtime.topoBytes) :
    ProverX64V3Clmul.Runtime.Statics (addrOf topologyLabel + BitVec.ofNat 64 i) :=
  .inl (inRange_of_lt _ hi)

/-- `TOPOLOGY`'s bytes are the dispatch's shared bytes, at any lines and memory. -/
theorem topo_shared (X : Disp) (lines : Nat → BitVec 64 × Nat) (d : DataMem) {i : Nat}
    (hi : i < ProverX64V3Clmul.Runtime.topoBytes) :
    X.Shared lines d (addrOf topologyLabel + BitVec.ofNat 64 i) :=
  .inr (.inl (.inl (topo_statics hi)))

/-- `TOPOLOGY`'s bytes are no outer memory. -/
theorem topo_notOut (he : Entry c) {i : Nat} (hi : i < ProverX64V3Clmul.Runtime.topoBytes) :
    ¬Out c (addrOf topologyLabel + BitVec.ofNat 64 i) := by
  have hs := topo_shared c.X c.lines c.m0.dmem hi
  rintro (h | h | h)
  · exact (he.disp.own _ hs).1 h
  · exact he.stackX _ (he.out_stack h).1 hs
  · exact (he.disp.apart _ h).1 (topo_statics hi)

/-- **The entry's writable regions hold no shared byte** (the frame, the opening, the
transcript). -/
theorem entry_notShared (he : Entry c) {r : Nat} {b : BitVec 64} {n : Nat}
    (hro : r ∉ entryC.ro) (hr : (entryC.regions (gE c))[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬c.X.Shared c.lines c.m0.dmem (b + BitVec.ofNat 64 i) := by
  rw [entry_regions] at hr
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  match r, hr with
  | 0, hr => cases hr; exact he.stackX _ (he.frame_stack hi)
  | 1, hr => cases hr; exact he.objX _ (.inl (inRange_of_lt _ hi))
  | 3, hr => cases hr; exact he.objX _ (.inr (.inr (.inl (inRange_of_lt _ hi))))
  | 2, _ => exact absurd (by simp) hro'
  | 4, _ => exact absurd (by simp) hro'
  | 5, _ => exact absurd (by simp) hro'
  | 6, _ => exact absurd (by simp) hro'
  | 7, _ => exact absurd (by simp) hro'
  | r + 8, hr => simp at hr

/-- **The entry's writable regions are apart from `posix_memalign`'s GOT slot.** -/
theorem entry_apart_pm (he : Entry c) {r : Nat} {b : BitVec 64} {n : Nat}
    (hro : r ∉ entryC.ro) (hr : (entryC.regions (gE c))[r]? = some (b, n)) :
    Apart (gotAddr "posix_memalign") 8 b n := by
  have hpm : "posix_memalign" ∈ runtimeSyms := by simp [runtimeSyms]
  rw [entry_regions] at hr
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  match r, hr with
  | 0, hr =>
    cases hr
    exact Apart.symm' (apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.rt.2.2.2.2.2 _ hpm i hi (he.stack_of_frame h))
  | 1, hr =>
    cases hr
    exact Apart.symm' (apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.gotApart.1 _ hpm i hi h)
  | 3, hr =>
    cases hr
    exact Apart.symm' (apart_of_bytes (by decide) (by decide) fun i hi h ↦
      he.gotApart.2 _ hpm i hi h)
  | 2, _ => exact absurd (by simp) hro'
  | 4, _ => exact absurd (by simp) hro'
  | 5, _ => exact absurd (by simp) hro'
  | 6, _ => exact absurd (by simp) hro'
  | 7, _ => exact absurd (by simp) hro'
  | r + 8, hr => simp at hr

end

/-! ## The step -/

public section

variable [Host] {k : Nat} {c : Call}

omit [Host] in
theorem c1272T0_regions (g : Nat → BitVec 64) :
    c1272T0.regions g = c1272.regions g ++ [(g 125, ProverX64V3Clmul.Runtime.topoBytes), (g 126, 8)] := by
  simp [Cut.regions, c1272T0, c1272, topoCut0, topoRs, base, List.map_append]

omit [Host] in
theorem c1272T0_ro : c1272T0.ro = entryC.ro ++ [8, 9] := rfl

/-- **`TOPOLOGY`'s region and `posix_memalign`'s slot are new regions of `c1272T0`.** -/
theorem fresh_topo (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1272 (PDiv c) g st) {d : MachineData}
    (hk : Kept c.m0.dmem d.dmem) {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    (hdisp : DispAt c.X σc lines d.dmem) :
    Fresh2 c.m0 d (Out c) c1272T0 (gOf σTopo (c1272.envAt k g st.data)) 8 := by
  set g' := gOf σTopo (c1272.envAt k g st.data)
  have hE : OnEntry c1272 := ⟨rfl, rfl⟩
  have h125 : g' 125 = addrOf topologyLabel := rfl
  have h126 : g' 126 = gotAddr "posix_memalign" := rfl
  -- `c1272T0`'s first eight regions are the entry's.
  have hlow : (c1272.regions g') = entryC.regions (gE c) := by
    rw [← regions_onEntry hA hE]
    show c1272.rs.map (fun p ↦ (g' p.1, p.2)) = c1272.rs.map (fun p ↦ (g p.1, p.2))
    refine List.map_congr_left fun p hp ↦ ?_
    rw [show c1272.rs = rs0 from rfl, rs0_eq] at hp
    have : g' p.1 = g p.1 := gOf_keep fun q hq ↦ by
      simp only [σTopo, List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hq with rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    rw [this]
  have hlen : (c1272.regions g').length = 8 := by rw [hlow]; rfl
  have hpm : "posix_memalign" ∈ runtimeSyms := by simp [runtimeSyms]
  have hpmc := he.got_clean hpm
  intro r hr b n hb
  rw [c1272T0_regions, hlow] at hb
  rw [List.getElem?_append_right (by rw [← hlow]; omega)] at hb
  have hlow' : (entryC.regions (gE c)).length = 8 := rfl
  rw [hlow'] at hb
  -- Another region `r2` with which `r`'s must be apart: an entry region, not read-only.
  have hother : ∀ r2 b2 n2, r2 ≠ r → (c1272T0.regions g')[r2]? = some (b2, n2) →
      (r ∉ c1272T0.ro ∨ r2 ∉ c1272T0.ro) → r2 < 8 ∧ r2 ∉ entryC.ro ∧
        (entryC.regions (gE c))[r2]? = some (b2, n2) := fun r2 b2 n2 hne hb2 hro ↦ by
    have hr89 : r = 8 ∨ r = 9 := by
      rcases Nat.lt_or_ge (r - 8) 2 with h | h
      · omega
      · rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
    have hrro : r ∈ c1272T0.ro := by rw [c1272T0_ro]; rcases hr89 with rfl | rfl <;> simp
    have hr2 : r2 ∉ c1272T0.ro := hro.resolve_left (· hrro)
    have h8 : r2 < 8 := by
      by_contra h
      have : r2 = 8 ∨ r2 = 9 := by
        rw [c1272T0_regions, hlow, List.getElem?_append_right (by rw [hlow']; omega), hlow']
          at hb2
        rcases Nat.lt_or_ge (r2 - 8) 2 with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
      exact hr2 (by rw [c1272T0_ro]; rcases this with rfl | rfl <;> simp)
    refine ⟨h8, fun h ↦ hr2 (by rw [c1272T0_ro]; exact List.mem_append_left _ h), ?_⟩
    rw [c1272T0_regions, hlow, List.getElem?_append_left (by rw [hlow']; exact h8)] at hb2
    exact hb2
  have hnb : c1272T0.born = [] := rfl
  match r - 8, hb with
  | 0, hb =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped hdisp.pub.topo, hdisp.pub.topoNw,
      fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ i hi ↦ topo_notOut he hi, by rw [hnb]; simp⟩
    obtain ⟨-, hro2, he2⟩ := hother r2 b2 n2 hne hb2 hro
    have hn2 : 0 < n2 := by
      rw [entry_regions] at he2
      have := List.mem_of_getElem? he2
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
        ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    exact apart_sep (P := c.X.Shared c.lines c.m0.dmem)
      (Q := fun p ↦ ¬c.X.Shared c.lines c.m0.dmem p) (by decide) hn2
      (fun i hi ↦ topo_shared c.X c.lines c.m0.dmem hi)
      (fun i hi ↦ entry_notShared he hro2 he2 hi) fun _ h1 h2 ↦ h2 h1
  | 1, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ hk _ (hpmc.2.1 i hi), hpmc.1, fun r2 b2 n2 hne hb2 hro ↦ ?_,
      fun _ i hi ↦ hpmc.2.2 i hi, by rw [hnb]; simp⟩
    obtain ⟨-, hro2, he2⟩ := hother r2 b2 n2 hne hb2 hro
    exact entry_apart_pm he hro2 he2
  | j + 2, hb => simp at hb

/-- **`TOPOLOGY`'s region and `posix_memalign`'s slot join the cut** (`c1272` to `c1272T`, the
machine unchanged): the ghosts `125`, `126` their bases. -/
theorem c1272T_step (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1272 (PDiv c) g st) :
    At2 k c.m0 2008 (Out c) NoH c1272T (PDiv c) (gOf σTopo (c1272.envAt k g st.data)) st := by
  set g' := gOf σTopo (c1272.envAt k g st.data)
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hA.p.p.run
  have hlow : ∀ i < 125, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
    simp only [σTopo, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp <;> omega
  have h0 : At2 k c.m0 2008 (Out c) NoH c1272T0 (PDiv c) g' st := by
    have hb0 := region0 hA rfl
    refine At2.nextF (B := c1272T0) (H' := NoH) hA hA.m hA.pc e1272T (fresh_topo he hA hA.kept hr.disp)
      (fun q hq ↦ by cases hq) (fun q hq ↦ ?_) (covered_cov (fun _ _ ↦ rfl) e1272T_cov fun a h ↦ h)
      (hA.p.congr hlow)
    simp only [c1272T0, topoCut0, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c1272T0.regions g')[0]? = _
    rw [Cut.regions_get]
    show some (g' 17, 2016) = _
    rw [hlow 17 (by decide), hA.fixed.base_eq]
  have hpm : "posix_memalign" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := (hr.frame.2.2.2.2.2.1 _ hpm).1
  have hb8 : (c1272T0.envAt k g' st.data).base 8 = addrOf topologyLabel := by
    rw [Env.base_eq (n := ProverX64V3Clmul.Runtime.topoBytes)]
    show (c1272T0.regions g')[8]? = _
    rw [c1272T0_regions]; rfl
  have hb9 : (c1272T0.envAt k g' st.data).base 9 = gotAddr "posix_memalign" := by
    rw [Env.base_eq (n := 8)]
    show (c1272T0.regions g')[9]? = _
    rw [c1272T0_regions]; rfl
  refine At2.relabel h0 (labs := c1272T0.labels ++ topoLabs) (ws := c1272T0.words ++ [pmWord])
    (fun l r hl ↦ ?_) (fun w hw i hi ↦ ?_)
  · rw [List.lookup_append] at hl
    cases hl0 : c1272T0.labels.lookup l with
    | some r0 =>
      rw [hl0] at hl
      cases hl
      exact h0.m.labels l r hl0
    | none =>
      rw [hl0] at hl
      simp only [Option.none_or, topoLabs] at hl
      by_cases ht : l = topologyLabel
      · subst ht
        simp at hl
        subst hl
        exact hb8
      · by_cases hp : l = pmGot
        · subst hp
          have : (pmGot == topologyLabel) = false := by decide
          simp [List.lookup, this] at hl
          subst hl
          exact hb9
        · simp [List.lookup, beq_false_of_ne ht, beq_false_of_ne hp] at hl
  · rcases List.mem_append.mp hw with hw | hw
    · exact h0.m.known w hw i hi
    · simp only [List.mem_singleton] at hw
      subst hw
      show st.data.dmem.get? ((c1272T0.envAt k g' st.data).base 9 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb9, Nat.zero_add]
      exact ProverX64V3Clmul.BitFold.bytes_of_wordAt hgot i hi

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1272T_step
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.fresh_topo

end ProverX64V3Clmul.KeccakGkr.Prove
