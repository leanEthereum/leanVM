module

public import ProverAsm.Layout.X64.Build.S2BScanC
public import ProverAsm.Bus.X64.Sort.Kit

/-!
# `split_stack` (S2), its placements' scan: the pairs kept

A walk of the placements writes the frame, `IN_TASK`, the allocations' `Vec` buffers and its extra dirty ranges
(`limB_cases`); none is a byte of the pairs' block, which is apart from those buffers (`Blks`) and was handed out
along the fragment (`FreshB`). So the pairs stay (`pairsB_walk`).

- `limB_cases`: a byte a walk of the placements writes;
- `pairsB_walk`: the pairs across a walk that writes none of their block but its extra dirty ranges;
- `pairSlot_eval`, `noWrap_slot`, `fresh2_in`: the next pair's slot, inside the pairs' block, a born region;
- `XP`: the facts at a push.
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
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte a walk of the placements writes**: the frame's, `IN_TASK`'s, an allocated `Vec` buffer's, or one of the
cut's extra dirty ranges'. -/
theorem limB_cases (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hA : At2 k m0 8 Out H A P g st)
    {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} (hAr : A.rs = rsB xs)
    (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hb : VecBlks σs T sc m0 true true g σ st.data) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) (limS2 A) q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ InRange (g 98) 864 q ∨
      InRange (g 99) 648 q ∨ InLim (A.envAt k g st.data) dx q := by
  obtain ⟨t, ht, hrest⟩ := hq
  have hq1 : ∀ {t'}, t' = t → InLim (A.envAt k g st.data) [t'] q := fun e => ⟨_, List.mem_singleton.mpr e.symm, by
    subst e; exact hrest⟩
  have hreg : ∀ r < rD + 2, (A.envAt k g st.data).regions[r]? =
      ((rsS2 true true)[r]?).map fun p : Nat × Nat => (g p.1, p.2) := fun r hr => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hAr, rsB_lt xs hr]
  rcases limB_mem hAd ht with ht | rfl | rfl | rfl | ht
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap (by decide)
      ⟨t, ht, hrest⟩)
  · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      rw [hreg 4 (by decide), show (rsS2 true true)[4]? = some (56, 1) from rfl, Option.map_some, hg56]
    exact .inr (.inl (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) (hq1 rfl)))
  · have hr : (A.envAt k g st.data).regions[rD]? = some (g 98, 864) := by
      rw [hreg rD (by omega)]; rfl
    exact .inr (.inr (.inl (inRange_of_inLim hr (hb.1 rfl).1.1.2.2.2.1 (Nat.le_refl _) (hq1 rfl))))
  · have hr : (A.envAt k g st.data).regions[rD + 1]? = some (g 99, 648) := by
      rw [hreg (rD + 1) (by omega)]; rfl
    exact .inr (.inr (.inr (.inl (inRange_of_inLim hr (hb.2 rfl).1.1.2.2.2.1 (Nat.le_refl _) (hq1 rfl)))))
  · exact .inr (.inr (.inr (.inr ⟨t, ht, hrest⟩)))

/-- **The pairs across a walk of the placements** that writes none of their block's bytes among its extra dirty
ranges. -/
theorem pairsB_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) {xs : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} (hAr : A.rs = rsB xs)
    (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} {ps : List (Nat × Placement)} (hx : X829 σs T sc m0 a g σ st.data)
    (hp : PairsB σs T sc m0 a ps g σ st.data) (hlen : ps.length ≤ (g 167).toNat)
    (hdx : ∀ q, InLim (A.envAt k g st.data) dx q → InRange (g 166) (24 * ps.length) q → False)
    {S' : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S' st1.data)
    (hw : writesWithin S' (limS2 A) = true) :
    ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 st1.data.dmem (g 166) (ps.map tri) := by
  have hs := hm.sameOutside_within hA.wf hw
  have hvb : VecBlks σs T sc m0 true true g σ st.data :=
    (X829.blks (env := A.envAt k g st.data) hx).1
  obtain ⟨hbl, hpw⟩ := hp.1
  have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
  refine ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.tripleAt_local hp.2.1 fun i hi => ?_
  rw [List.length_map] at hi
  have hin : InRange (g 166) (24 * (g 167).toNat) (g 166 + BitVec.ofNat 64 i) := by
    exact inR _ (by have := Nat.mul_le_mul_left 24 hlen; omega)
  have hf := (hbl _ hmem (by omega)).1
  refine hs _ fun hq => ?_
  rcases limB_cases h hA hAr hAd hg56 hvb hq with hq | hq | hq | hq | hq
  · exact (fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hf hin).2 hq
  · exact (fixed_it h hS8 hq).not_src (fun _ h => absurd h List.not_mem_nil) (src_fresh hf hin)
  · have h98 : (g 98, 864) ∈ LU a g 27 := by simp [LU, LO, L1]
    exact (List.pairwise_append.mp hpw).2.2 _ h98 _ (List.mem_singleton_self _) _ hq hin
  · have h99 : (g 99, 648) ∈ LU a g 27 := by simp [LU]
    exact (List.pairwise_append.mp hpw).2.2 _ h99 _ (List.mem_singleton_self _) _ hq hin
  · exact hdx _ hq (inR _ hi)

/-- **A region inside a block handed out along the fragment, born at a cut** (its last), is `Fresh2`: each other
region's bytes none of the start's runtime's, data memory at the start and on no scratch's line, or apart from the
block. -/
theorem fresh2_in (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) {xb : BitVec 64} {xn : Nat}
    (hb : (B.regions g')[p]? = some (xb, xn)) (hpos : 0 < xn) (hnw : NoWrap xb xn) {y : BitVec 64 × Nat}
    (hin : ∀ j < xn, InRange y.1 y.2 (xb + BitVec.ofNat 64 j)) {σ : RtState} {d : MachineData}
    (hf : FreshB σs T sc [] σ m0 y d)
    (hreg : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) →
      (0 < n2 ∧ ∀ j < n2, ¬ σs.own (b2 + BitVec.ofNat 64 j) ∧ (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome ∧
        ∀ z ∈ sc.blocks T, ¬ InRange z.1 z.2 (b2 + BitVec.ofNat 64 j)) ∨
      (0 < n2 ∧ ∀ q, InRange y.1 y.2 q → ¬ InRange b2 n2 q)) :
    Fresh2 m0 d (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) B g' p := by
  obtain ⟨⟨-, -, hmap, -, hsrc⟩, -, -⟩ := hf
  refine fresh2_new hlen hborn hb (fun i hi => ?_) hnw (fun r2 b2 n2 hne hb2 _ => ?_) (fun i hi => ?_)
  · obtain ⟨j, hj, he⟩ := inRange_eq (hin i hi)
    rw [he]
    exact hmap j hj
  · have hn2 : 0 < n2 := by rcases hreg r2 b2 n2 hne hb2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    have hy := hin i hi
    rcases hreg r2 b2 n2 hne hb2 with ⟨-, hs⟩ | ⟨-, hap'⟩
    · obtain ⟨ho, hsome, hline⟩ := hs j hj
      rw [← hj'] at ho hsome hline
      obtain ⟨t, ht, he⟩ := inRange_eq hy
      rw [he] at ho hsome hline
      rcases hsrc t ht with hown | hu | ⟨z, hz, hz'⟩
      · exact ho hown
      · unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at hsome
        cases hsome
      · rw [List.append_nil] at hz
        exact hline z hz hz'
    · exact hap' _ hy (by rw [hj']; exact inR _ hj)
  · obtain ⟨t, ht, he⟩ := inRange_eq (hin i hi)
    rw [he]
    rcases hsrc t ht with hown | hu | hz
    · exact .inl (outB_own h hS8 hown)
    · exact .inr (Option.isNone_iff_eq_none.mp hu)
    · rw [List.append_nil] at hz
      exact .inl (line_outB h (by rwa [List.append_nil]))

end

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- `o + m` bytes into a range that does not wrap, `m` bytes do not wrap. -/
theorem noWrap_slot {b : BitVec 64} {n o m : Nat} (h : NoWrap b n) (hom : o + m ≤ n) :
    NoWrap (b + BitVec.ofNat 64 o) m := by
  unfold NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := Nat.mod_le (b.toNat + o % 2 ^ 64) (2 ^ 64)
  have h2 := Nat.mod_le o (2 ^ 64)
  generalize 2 ^ 64 = M at *
  omega

/-- **The next pair's slot**, `rax + 24 rbp` as the push computes it. -/
theorem pairSlot_eval {env : Env} {len : Nat} (hl : (env.vars 168).toNat = len) :
    slotS.eval env = env.vars 166 + BitVec.ofNat 64 (24 * len) := by
  have e : (env.vars 168 + env.vars 168 * 2) * 8 = BitVec.ofNat 64 (24 * len) := by
    subst hl
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add,
      BitVec.mul_comm]
    rfl
  simp only [slotS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show (BitVec.ofNat 64 2 : BitVec 64) = 2 from rfl, show (BitVec.ofNat 64 8 : BitVec 64) = 8 from rfl, e]

/-- **At a push** (`cP k`) of placement `k - 1`: the pairs the placed columns among the first `k - 1`, fewer than
the capacity, placement `k - 1`'s words at ghosts 169, 170, the next pair's slot (ghost 172) right past them. -/
def XP (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ g 171 = g 40 ∧ 0 < k ∧ k ≤ 210 ∧
    (g 168).toNat = (pairsUpTo a.layout.placements (k - 1)).length ∧
    (pairsUpTo a.layout.placements (k - 1)).length < (g 167).toNat ∧
    PairsB σs T sc m0 a (pairsUpTo a.layout.placements (k - 1)) g σ d ∧
    (∃ p, a.layout.placements.getD (k - 1) none = some p ∧ g 169 = BitVec.ofNat 64 p.variableCount ∧
      g 170 = BitVec.ofNat 64 p.index) ∧
    g 172 = g 166 + BitVec.ofNat 64 (24 * (pairsUpTo a.layout.placements (k - 1)).length)

end

end

end ProverAsm.Layout.X64.Build
