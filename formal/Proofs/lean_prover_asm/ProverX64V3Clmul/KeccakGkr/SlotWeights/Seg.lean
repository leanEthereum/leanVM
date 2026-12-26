module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Zero
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Mul

/-!
# `slot_weights`' segments

For each segment `s < count` (`oC`, the bound check on `eq`), for each `j < 1600` (`iC`, the bound
checks on the weights and on the output; `cC` past them), the product `eq[s] · weights[j]` (cut at
`aC` and `bC`, `Mul`) stored at the output's entry `1600 (first + s) + j`.

- `SegI`: the ghosts at the weights' cuts; `PI`, `PC`, `PA`, `PB` the facts there.
- `Outs.keep`, `Outs.store`: the output's entries across a walk that writes the frame, or the frame
  and one entry.
- `edgeO`, `edgeI`, `edgeC`, `edgeA`, `edgeB`: the edges; `segs_spec` the loop by `Cfg.spec2`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Field.Powers (gOf_keep gOf_given apart_of_ne lo64 hi64 eval_cl_lo eval_cl_hi)
open ProverAsm.FieldE (F192 mul mulUnreduced)

set_option Elab.async false

@[expose] public section

/-- The segment at the weights' cuts: ghost `28` is one past it. -/
abbrev segOf (g : Nat → BitVec 64) : Nat := (g 28).toNat - 1

/-- The weight at the weights' cuts. -/
abbrev jOf (g : Nat → BitVec 64) : Nat := (g 34).toNat

/-- `eq[s]`. -/
abbrev eqS (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) : E :=
  ProverAsm.Mle.eqWeight (rOf sh c) (segOf g)

/-- `weights[j]`. -/
abbrev wJ (c : KeccakClaim) (g : Nat → BitVec 64) : E := c.weights.getD (jOf g) 0

/-- **The weights' ghosts** (`iC` to `bC`): the segment `s` (ghost `28` is `s + 1`) and its
`SegG`, `j` (34) below `1600` and at most the weights' length, `24 j` (35), `eq[s]`'s address
(33), the weight's (36) and the output entry's (37, `16` below the cursor). -/
structure SegI (sh : Shape) (c : KeccakClaim) (wp : BitVec 64) (first count : Nat)
    (g : Nat → BitVec 64) : Prop where
  one : 1 ≤ (g 28).toNat
  seg : SegG c wp first count (segOf g) g
  sle : (g 28).toNat ≤ nOf sh c
  jlt : jOf g < 1600
  jle : jOf g ≤ c.weights.length
  g35 : g 35 = BitVec.ofNat 64 (24 * jOf g)
  g33 : g 33 = g 22 + BitVec.ofNat 64 (24 * segOf g)
  g36 : g 36 = g 31 + g 35
  g37 : g 37 + 16#64 = g 30 + g 35

/-- **At the weights' head** (`iC`). -/
def PI [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (wp : BitVec 64) (first count : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LoopF rt S σ X lines D m0 sh c g d ∧ SegI sh c wp first count g ∧
    Outs sh c first (segOf g) (jOf g) g d.dmem

/-- **Past the bound checks** (`cC`): `j` below the weights' length, the entry below the
output's. -/
def PC [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (wp : BitVec 64) (first count : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PI rt S σ X lines D m0 sh c wp first count g d ∧ jOf g < c.weights.length ∧
    1600 * (first + segOf g) + jOf g < lenOf sh

/-- **Before the first `vpshufb`** (`aC`): the factors `eq[s]`, `weights[j]` and the ghosts
`AVals` names. -/
def PA [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (wp : BitVec 64) (first count : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC rt S σ X lines D m0 sh c wp first count g d ∧
    pV (aC.envAt k g d) = ProverAsm.Mle.F192.ofE (eqS sh c g) ∧
    xV (aC.envAt k g d) = ProverAsm.Mle.F192.ofE (wJ c g) ∧ AVals (aC.envAt k g d)

/-- **Before the second `vpshufb`** (`bC`): the factors, `BVals`, `d_2`'s qwords and `c_2` (50). -/
def PB [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (wp : BitVec 64) (first count : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC rt S σ X lines D m0 sh c wp first count g d ∧
    pV (bC.envAt k g d) = ProverAsm.Mle.F192.ofE (eqS sh c g) ∧
    xV (bC.envAt k g d) = ProverAsm.Mle.F192.ofE (wJ c g) ∧ BVals (bC.envAt k g d) ∧
    g 48 = lo64 (mulUnreduced (pV (bC.envAt k g d)) (xV (bC.envAt k g d))).d2 ∧
    g 49 = hi64 (mulUnreduced (pV (bC.envAt k g d)) (xV (bC.envAt k g d))).d2 ∧
    g 50 = ProverAsm.Field.reduceHalves (g 48) (g 49)

end

/-! ## The output's entries -/

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d d' : MachineData}

/-- **The output's entries across a walk that writes only the frame.** -/
theorem Outs.keep (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g : Nat → BitVec 64} {s j : Nat} (hO : Outs sh c first s j g d.dmem)
    (hL : LoopF rt S σ X lines D m0 sh c g d) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk) (hW : ∀ p, Wk p → Fr m0 p) :
    Outs sh c first s j g d'.dmem := fun e he ↦
  EAt.of_agree (hO e he) fun t ht ↦ by
    obtain ⟨-, -, -, hborn⟩ := hL.out_sub (e := e) (n := 24) (by omega) (by omega)
    exact hs _ fun h ↦ born_not_fr hpre (hborn t ht) (hW _ h)

/-- **The output's entries across a walk that writes the frame and entry `e0`** with its value. -/
theorem Outs.store (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g : Nat → BitVec 64} {s j : Nat} (hO : Outs sh c first s j g d.dmem)
    (hL : LoopF rt S σ X lines D m0 sh c g d) (he0 : 1600 * (first + s) + j < lenOf sh)
    {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → Fr m0 p ∨
      InRange (g 25 + BitVec.ofNat 64 (24 * (1600 * (first + s) + j))) 24 p)
    (hst : EAt d'.dmem (g 25 + BitVec.ofNat 64 (24 * (1600 * (first + s) + j)))
      (swAt sh c first s (j + 1) (1600 * (first + s) + j))) :
    Outs sh c first s (j + 1) g d'.dmem := fun e he ↦ by
  by_cases hee : e = 1600 * (first + s) + j
  · subst hee
    exact hst
  have hsw : swAt sh c first s (j + 1) e = swAt sh c first s j e := by
    unfold swAt
    split <;> split <;> first | rfl | (exfalso; omega)
  rw [hsw]
  refine EAt.of_agree (hO e he) fun t ht ↦ ?_
  obtain ⟨-, hnwe, hea, hborn⟩ := hL.out_sub (e := e) (n := 24) (by omega) (by omega)
  unfold NoWrap at hnwe
  obtain ⟨-, hnw0, he0a, -⟩ := hL.out_sub (e := 1600 * (first + s) + j) (n := 24) (by omega)
    (by omega)
  unfold NoWrap at hnw0
  refine hs _ fun h ↦ ?_
  rcases hW _ h with h | h
  · exact born_not_fr hpre (hborn t ht) h
  · rw [inRange_num he0a (by omega), toNat_add_of_lt (by omega), hea] at h
    rw [hea] at hnwe
    omega

/-- **`n` bytes from offset `o` of a block of the run**: data memory, not wrapping, held by the
run (the runtime's, unmapped or `D`'s at the entry). -/
theorem Run.sub {bl : List (BitVec 64 × Nat)} (h : Run rt S σ X lines D m0 bl d) {b : BitVec 64}
    {N : Nat} (hb : (b, N) ∈ bl) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ N) :
    Mapped d.dmem (b + BitVec.ofNat 64 o) n ∧ NoWrap (b + BitVec.ofNat 64 o) n ∧
      (b + BitVec.ofNat 64 o).toNat = b.toNat + o ∧
      ∀ i < n, σ.own (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        (m0.dmem.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isNone ∨
        D (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hnw, hborn⟩ := Run.block h hb
  have hnw' : b.toNat + N ≤ 2 ^ 64 := hnw
  have hidx : ∀ i, b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) :=
    fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have he : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_of_lt (by omega)
  refine ⟨fun i hi ↦ by rw [hidx]; exact hmap _ (by omega), by unfold NoWrap; rw [he]; omega, he,
    fun i hi ↦ by rw [hidx]; exact hborn _ (inRange_add (by omega) (by omega))⟩

/-- **A cut with one new born region after the base regions**, `n` bytes the run holds: the
region is new there. -/
theorem fresh_born1 (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {B : Cut2}
    {x n : Nat} (hrs : B.rs = baseRs ++ [(x, n)]) (hborn6 : 6 ∈ B.born) {g : Nat → BitVec 64}
    (hfix : Fixed m0 frameBytes g) (hl : Labs g) (hn : 0 < n) (hmap : Mapped d.dmem (g x) n)
    (hnw : NoWrap (g x) n)
    (hborn : ∀ i < n, σ.own (g x + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (g x + BitVec.ofNat 64 i)).isNone ∨ D (g x + BitVec.ofNat 64 i)) :
    Fresh2 m0 d (Out S σ D m0) B g 6 := by
  intro r hr b n' hb
  rw [Cut.regions_get, hrs] at hb
  have hr6 : r = 6 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp [baseRs]; omega)] at hb
    cases hb
  subst hr6
  simp only [baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun hnb ↦ absurd hborn6 hnb, fun _ i hi ↦ ?_⟩
  · have hr2 : r2 < 6 := by
      rw [Cut.regions_get, hrs] at hb2
      by_contra hc
      rw [List.getElem?_eq_none (by simp [baseRs]; omega)] at hb2
      cases hb2
    have hb2' : (({ B.toCut with rs := baseRs } : Cut).regions g)[r2]? = some (b2, n2) := by
      rw [← regions_prefix (B := B.toCut) hrs hr2]; exact hb2
    exact born_apart_base hpre rfl hfix hl hn hnw hborn hb2'
  · rcases hborn i hi with h | h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr (.inr h))

/-- `eq`'s length, `2^n` for `n < 59`. -/
theorem nOf_lt (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) : nOf sh c < 2 ^ 59 :=
  Nat.pow_lt_pow_right (by decide) (by have := hpre.eqLen; simp only [rOf, List.length_drop]; omega)

/-- **A range the run's blocks hold is apart from one of the entry's data memory that is no
outer memory.** -/
theorem born_apart {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2) (hnw : NoWrap b n)
    (hborn : ∀ i < n, σ.own (b + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isNone ∨ D (b + BitVec.ofNat 64 i))
    (h2 : ∀ j < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome ∧
      ¬ Out S σ D m0 (b2 + BitVec.ofNat 64 j)) :
    Apart b n b2 n2 := by
  refine apart_of_ne hn hn2 hnw fun i hi j hj he ↦ ?_
  obtain ⟨hs, hno⟩ := h2 j hj
  rw [← he] at hs hno
  rcases hborn i hi with h | h | h
  · exact hno (.inl h)
  · exact not_isNone_of_isSome hs h
  · exact hno (.inr (.inr h))

omit [Kraken.Labels] in
theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢; omega

omit [Kraken.Labels] in
/-- Sub-ranges of apart ranges that do not wrap are apart. -/
theorem Apart.sub {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) {o1 n1 o2 m2 : Nat} (h1 : o1 + n1 ≤ n) (h2 : o2 + m2 ≤ m) (hn1 : 0 < n1)
    (hm2 : 0 < m2) : Apart (a + BitVec.ofNat 64 o1) n1 (b + BitVec.ofNat 64 o2) m2 := by
  unfold NoWrap at ha hb
  unfold Apart at h ⊢
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

/-- **`n` bytes from offset `o` of a range of the precondition** apart from `out`: the entry's
data memory, no outer memory, kept along the run. -/
theorem Area.bytes (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {a : BitVec 64}
    {N : Nat} (h : Area S σ D m0 a N) {o n : Nat} (hon : o + n ≤ N) :
    ∀ j < n, (m0.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome ∧
      ¬ Out S σ D m0 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨h.1 _ (by omega), Area.not_out hpre h (by omega)⟩

/-- **The frame and the return address are apart from a range of the precondition.** -/
theorem Area.apart_frame (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {a : BitVec 64} {N : Nat} (h : Area S σ D m0 a N) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ N) :
    Apart (rspOf m0 - BitVec.ofNat 64 frameBytes) 136 (a + BitVec.ofNat 64 o) n := by
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  have hnw : a.toNat + N ≤ 2 ^ 64 := h.2.1
  have hap := h.2.2.1
  unfold Apart at hap ⊢
  rw [stack_toNat hpre] at hap
  rw [toNat_sub_of_le (by unfold frameBytes at *; omega), toNat_add_of_lt (by omega)]
  unfold frameBytes at *
  omega

/-- **An element's loads** where its limbs are in memory at a region's base. -/
theorem loads_of_eAt {env : Env} {r : Nat} {e : E} (h : EAt env.mem0 (env.base r) e) :
    (Sym.load r 0 8).eval env = (ProverAsm.Mle.F192.ofE e).c0 ∧
      (Sym.load r 8 8).eval env = (ProverAsm.Mle.F192.ofE e).c1 ∧
      (Sym.load r 16 8).eval env = (ProverAsm.Mle.F192.ofE e).c2 := by
  have hv : ∀ v : BitVec 64, BitVec.ofNat 64 v.toNat = v := fun v ↦ by simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Sym.eval]
  · rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (off := 0)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.1), hv]
  · rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (off := 8) h.2.1, hv]
  · rw [ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (off := 16) h.2.2, hv]

/-- **`eq[s]` at its region's base** (ghost `33`). -/
theorem PI.eqS_at {g : Nat → BitVec 64} (h : PI rt S σ X lines D m0 sh c wp first count g d) :
    EAt d.dmem (g 33) (eqS sh c g) := by
  obtain ⟨hL, hI, -⟩ := h
  rw [hI.g33]
  exact hL.eqv _ (by have := hI.one; have := hI.sle; unfold segOf; omega)

/-- `out` and the weights are apart. -/
theorem out_weights_apart (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hw : 0 < c.weights.length) : Apart (reg m0 .rdi) 24 wp (24 * c.weights.length) := by
  have h := (List.pairwise_cons.mp hpre.apart).1 (wp, 24 * c.weights.length) (by simp)
  rcases h with h | h | h
  · exact h
  · simp at h
  · simp only at h; omega

/-- **`weights[j]` at its region's base** (ghost `36`), past the bound check. -/
theorem PC.wJ_at (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g : Nat → BitVec 64} (h : PC rt S σ X lines D m0 sh c wp first count g d) :
    EAt d.dmem (g 36) (wJ c g) := by
  obtain ⟨⟨hL, hI, -⟩, hjw, -⟩ := h
  rw [hI.g36, hI.seg.g31, hI.g35, wJ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw,
    Option.getD_some]
  have hw := hpre.claim.weights (jOf g) hjw
  refine EAt.of_agree hw fun t ht ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Area.run_same hpre hpre.weightsA (out_weights_apart hpre (by omega)) hL.run (by omega)

/-- **`PC` across a walk that writes the frame**, the ghosts below `38` kept. -/
theorem PC.step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g g' : Nat → BitVec 64} (h : PC rt S σ X lines D m0 sh c wp first count g d)
    (hg : ∀ j < 38, g' j = g j) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk) (hW : ∀ p, Wk p → Fr m0 p) :
    PC rt S σ X lines D m0 sh c wp first count g' d' := by
  obtain ⟨⟨hL, hI, hO⟩, hjw, he0⟩ := h
  have hO' := Outs.keep hpre hO hL hs hW
  obtain ⟨one, ⟨lt, g29, g30, g31, g32⟩, sle, jlt, jle, g35, g33, g36, g37⟩ := hI
  have e := fun j (hj : j < 38) ↦ hg j hj
  have hO'' : Outs sh c first (segOf g') (jOf g') g' d'.dmem := by
    unfold Outs at hO' ⊢
    simp only [segOf, jOf, e 28 (by decide), e 34 (by decide), e 25 (by decide)]
    exact hO'
  refine ⟨⟨LoopF.step hpre hL (fun j h1 h2 ↦ hg j (by omega)) hk hdf hs fun p hp ↦ .inl (hW p hp),
    ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hO''⟩, ?_, ?_⟩ <;>
    simp only [segOf, jOf, e 28 (by decide), e 34 (by decide), e 25 (by decide),
      e 29 (by decide), e 30 (by decide), e 31 (by decide), e 32 (by decide), e 33 (by decide),
      e 22 (by decide), e 35 (by decide), e 36 (by decide), e 37 (by decide)] <;>
    assumption

omit [Kraken.Labels] in
/-- The output entry's address (ghost `37`). -/
theorem SegI.g37_eq {g : Nat → BitVec 64} (hI : SegI sh c wp first count g) :
    g 37 = g 25 + BitVec.ofNat 64 (24 * (1600 * (first + segOf g) + jOf g)) := by
  have := hI.g37
  rw [hI.seg.g30, hI.g35, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [show 24 * (1600 * (first + segOf g)) + 16 + 24 * jOf g =
    24 * (1600 * (first + segOf g) + jOf g) + 16 by ring, BitVec.ofNat_add, ← BitVec.add_assoc]
    at this
  have h2 := congrArg (fun x ↦ x - 16#64) this
  simp only [BitVec.add_sub_cancel] at h2
  exact h2

/-- **An entry a walk stores**: `24` bytes at a region's base, limb `j` the value of `v[j]`. -/
theorem entry_of_writes {env : Env} {Sx : SState} {m : MachineData} (hm : Match env Sx m) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (h24 : 24 ≤ sz)
    {v : List Sym} (hw : ∀ o < 24, findWrite r o Sx.mem = some (v.getD (o / 8) (.lit 0), o % 8))
    {x : E} (hx : ∀ j < 3, (v.getD j (.lit 0)).eval env =
      ProverX64V3Clmul.Pool.FillEq.limb (ProverAsm.Mle.F192.ofE x) j) :
    EAt m.dmem b x :=
  ProverX64V3Clmul.Mle.FillDbl.eAt_of_bytes fun i hi ↦ by
    rw [hm.mem r b sz hb i (by omega)]
    unfold memByte
    rw [hw i hi]
    dsimp only
    rw [hx _ (by omega)]

omit [Kraken.Labels] in
/-- The product of two elements' limbs is their product's. -/
theorem mul_ofE (a b : E) :
    mul (ProverAsm.Mle.F192.ofE a) (ProverAsm.Mle.F192.ofE b) = ProverAsm.Mle.F192.ofE (a * b) := by
  rw [← ProverX64V3Clmul.Mle.EqEval.ofE_toE (mul _ _), ProverAsm.FieldE.toE_mul,
    ProverAsm.Mle.F192.toE_ofE, ProverAsm.Mle.F192.toE_ofE]

omit [Kraken.Labels] in
/-- **The model's entry the product goes to**: `eq[s] · weights[j]`. -/
theorem swAt_store {g : Nat → BitVec 64} (hI : SegI sh c wp first count g) :
    swAt sh c first (segOf g) (jOf g + 1) (1600 * (first + segOf g) + jOf g) =
      eqS sh c g * wJ c g := by
  have hs := hI.sle
  have h1 := hI.one
  have hj := hI.jlt
  unfold swAt
  have hn : segOf g < 2 ^ (rOf sh c).length := by simp only [nOf] at hs; unfold segOf; omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
    show (1600 * (first + segOf g) + jOf g) / 1600 - first = segOf g by omega,
    show (1600 * (first + segOf g) + jOf g) % 1600 = jOf g by omega,
    ProverAsm.Mle.eqTable_getD _ hn]

omit [Kraken.Labels] in
/-- The writes of a walk from a cut over the base regions within `lim0`: the frame. -/
theorem lim0_fr {A : Cut2} {l : List (Nat × Nat)} (hrs : A.rs = baseRs ++ l) {g : Nat → BitVec 64}
    (hfix : Fixed m0 frameBytes g) (hT : frameBytes ≤ (rspOf m0).toNat) {dd : MachineData}
    {ret : BitVec 64} {a : BitVec 64} (h : InLim (A.toCut.env g dd ret) lim0 a) : Fr m0 a :=
  inLim_fr (cu := A.toCut) (by rw [hrs]; rfl) hfix hT (by simp [lim0]) h

end

/-! ## The edges -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

omit [Host] in
/-- The heap the loops write is the output, whose base ghost `25` an edge keeps. -/
theorem hb_keep {g g' : Nat → BitVec 64} (h : g' 25 = g 25) {a : BitVec 64} (ha : Hb sh g a) :
    Hb sh g' a := by
  unfold Hb at ha ⊢; rw [h]; exact ha

/-- **A segment's head**: `panic_bounds_check` (a stop) for `s = eq.len()`, else the weights'
head with `j = 0`. -/
theorem edgeO (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) oC
      (PO rt S σ X lines D m0 sh c wp first count) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) iC
        (PI rt S σ X lines D m0 sh c wp first count) g' st' (rtRel (SwRel σ X lines)) ∧ (g' 28).toNat = (g 28).toNat + 1)
          st := by
  have hvars : (oC.envAt k g st.data).vars = g := rfl
  obtain ⟨hL, hseg, hsn, hO⟩ := hA.p
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hN := nOf_lt hpre
  have hsmall := hpre.small
  have hcnt := hseg.lt
  refine At2.walk hp hA wO ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hc1 : (SBool.cmp .eq .W64 (.var 28) (.var 23)).eval (oC.envAt k g st.data) = false := hc.1
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, beq_eq_false_iff_ne] at hc1
  have hsl : (g 28).toNat < nOf sh c := by
    refine Nat.lt_of_le_of_ne hsn fun h ↦ hc1 ?_
    rw [hL.len]
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hso : SameOutside st.data.dmem st'.data.dmem (Fr m0) :=
    (hm.sameOutside_within hA.wf (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wO.1)).mono
      fun a h ↦ lim0_fr (A := oC) rfl hA.fixed hT' h
  have hk := hm.kept_ro hA.wf
  have hkeep : ∀ j, j < 28 ∨ (28 < j ∧ j < 33) ∨ 37 < j →
      gOf σI0 (oC.envAt k g st.data) j = g j := fun j hj ↦
    gOf_keep fun q hq he ↦ by
      simp only [σI0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at he <;> omega
  obtain ⟨r13, rbp⟩ := ok_wO_regs
  have g28 : (gOf σI0 (oC.envAt k g st.data) 28).toNat = (g 28).toNat + 1 := by
    rw [gOf_given (σ := σI0) rfl, r13]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have g33 : gOf σI0 (oC.envAt k g st.data) 33 = g 22 + BitVec.ofNat 64 (24 * (g 28).toNat) := by
    rw [gOf_given (σ := σI0) rfl, rbp]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, h64]
    omega
  have g34 : gOf σI0 (oC.envAt k g st.data) 34 = 0#64 := (gOf_given (σ := σI0) rfl).trans rfl
  have g35 : gOf σI0 (oC.envAt k g st.data) 35 = 0#64 := (gOf_given (σ := σI0) rfl).trans rfl
  have g36 : gOf σI0 (oC.envAt k g st.data) 36 = g 31 + 0#64 := by
    rw [gOf_given (σ := σI0) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
  have g37 : gOf σI0 (oC.envAt k g st.data) 37 + 16#64 = g 30 + 0#64 := by
    rw [gOf_given (σ := σI0) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    rw [BitVec.add_assoc]
    congr 1
  have hL' : LoopF rt S σ X lines D m0 sh c (gOf σI0 (oC.envAt k g st.data)) st'.data :=
    LoopF.step hpre hL (fun j h1 h2 ↦ hkeep j (by omega)) hk hm.df hso fun p hp ↦ .inl hp
  have hfix : Fixed m0 frameBytes (gOf σI0 (oC.envAt k g st.data)) :=
    hA.fixed.of_low fun j hj ↦ hkeep j (by omega)
  have hseg' : segOf (gOf σI0 (oC.envAt k g st.data)) = (g 28).toNat := by unfold segOf; omega
  obtain ⟨hmap6, hnw6, -, hborn6⟩ := Run.sub hL'.run List.mem_cons_self
    (o := 24 * (g 28).toNat) (n := 24) (by omega) (by omega)
  rw [hkeep 22 (by omega)] at hmap6 hnw6 hborn6
  refine .done _ (.inr ⟨_, hA.nextF (B := iC) hm hpc ok_wO.1 ?_ (fun q hq ↦ by cases hq)
    (bounds_table hpre rfl rfl hL'.labs)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wO.2 h))
      fun h ↦ .inr (hb_keep (hkeep 25 (by omega)) h)) ⟨hL', ?_, ?_⟩, g28⟩)
  · exact fresh_born1 hpre (B := iC) rfl (by decide) hfix hL'.labs (by decide)
      (by rw [g33]; exact hmap6) (by rw [g33]; exact hnw6) (by rw [g33]; exact hborn6)
  · obtain ⟨-, g29, g30, g31, g32⟩ := hseg
    refine ⟨by omega, ⟨by rw [hseg']; exact hcnt, ?_, ?_, ?_, ?_⟩, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hkeep 29 (by omega), hseg', g29]
    · rw [hkeep 30 (by omega), hseg', g30, hkeep 25 (by omega)]
    · rw [hkeep 31 (by omega), g31]
    · rw [hkeep 32 (by omega), g32]
    · rw [jOf, g34]; decide
    · rw [jOf, g34]; exact Nat.zero_le _
    · rw [jOf, g34, g35]; rfl
    · rw [g33, hseg', hkeep 22 (by omega)]
    · rw [g36, g35, hkeep 31 (by omega)]
    · rw [g37, g35, hkeep 30 (by omega)]
  · have hO' := Outs.keep hpre hO hL hso fun _ h ↦ h
    unfold Outs at hO' ⊢
    simp only [segOf, jOf] at hseg' ⊢
    rw [hseg', g34, BitVec.toNat_zero, hkeep 25 (by omega)]
    exact hO'

/-- **The weights' head**: `panic_bounds_check` (a stop) for `j = weights.len()` or for the entry
past the output, else past the checks. -/
theorem edgeI (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) iC
      (PI rt S σ X lines D m0 sh c wp first count) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      At2 k m0 frameBytes (Out S σ D m0) (Hb sh) cC
        (PC rt S σ X lines D m0 sh c wp first count) g st' (rtRel (SwRel σ X lines)))
      st := by
  have hvars : (iC.envAt k g st.data).vars = g := rfl
  obtain ⟨hL, hI, hO⟩ := hA.p
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hsmall := hpre.small
  have hcnt := hI.seg.lt
  have hwnw : wp.toNat + 24 * c.weights.length ≤ 2 ^ 64 := hpre.weightsA.2.1
  have hlenL := lenOf_le hL.slotLe
  refine At2.walk hp hA wI ⟨rfl, rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩),
      fun st' ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [stopEntries], hpc.1⟩),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hc1 := hc.1
  have hc2 := hc.2.1
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, Bool.not_eq_false',
    beq_eq_false_iff_ne, BitVec.ult, decide_eq_true_eq] at hc1 hc2
  -- `j` below the weights' length.
  have hjw : jOf g < c.weights.length := by
    refine Nat.lt_of_le_of_ne hI.jle fun h ↦ hc2 ?_
    rw [hI.seg.g32]
    apply BitVec.eq_of_toNat_eq
    rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold jOf; omega)]
  -- The output's entry below its length.
  have he0 : 1600 * (first + segOf g) + jOf g < lenOf sh := by
    have hs : BinOp.apply .shl .W64 (BitVec.ofNat 64 64) (g 24) = BitVec.ofNat 64 (lenOf sh) := by
      rw [hL.slot]
      exact (shl_table _ hL.slotLe).1
    rw [hs] at hc1
    simp only [BinOp.apply, low_W64, ext_W64, hI.seg.g29, BitVec.toNat_add, BitVec.toNat_ofNat,
      h64] at hc1
    unfold jOf at *
    have := (g 34).isLt
    omega
  have hso : SameOutside st.data.dmem st'.data.dmem (Fr m0) :=
    (hm.sameOutside_within hA.wf (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wI.1)).mono
      fun a h ↦ lim0_fr (A := iC) rfl hA.fixed hT' h
  have hk := hm.kept_ro hA.wf
  have hL' : LoopF rt S σ X lines D m0 sh c g st'.data :=
    LoopF.step hpre hL (fun _ _ _ ↦ rfl) hk hm.df hso fun p hp ↦ .inl hp
  have hk0 : KeptOff (SwRel σ X lines) m0.dmem st'.data.dmem := (hA.kept.trans hk).off
  -- The weight's address, the output entry's.
  have hj24 : 24 * jOf g + 24 ≤ 24 * c.weights.length := by omega
  have h36 : g 36 = wp + BitVec.ofNat 64 (24 * jOf g) := by rw [hI.g36, hI.seg.g31, hI.g35]
  have h37 : g 37 = g 25 + BitVec.ofNat 64 (24 * (1600 * (first + segOf g) + jOf g)) := by
    have := hI.g37
    rw [hI.seg.g30, hI.g35, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [show 24 * (1600 * (first + segOf g)) + 16 + 24 * jOf g =
      24 * (1600 * (first + segOf g) + jOf g) + 16 by ring, BitVec.ofNat_add, ← BitVec.add_assoc]
      at this
    have h2 := congrArg (fun x ↦ x - 16#64) this
    simp only [BitVec.add_sub_cancel] at h2
    exact h2
  obtain ⟨hmap8, hnw8, -, hborn8⟩ := Run.sub hL'.run (List.mem_cons_of_mem _ List.mem_cons_self)
    (o := 24 * (1600 * (first + segOf g) + jOf g)) (n := 24) (by omega) (by omega)
  have hwb := Area.bytes hpre hpre.weightsA (o := 24 * jOf g) (n := 24) hj24
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 frameBytes := hA.fixed.base_eq
  have hw8 : Apart (g 25 + BitVec.ofNat 64 (24 * (1600 * (first + segOf g) + jOf g))) 24
      (wp + BitVec.ofNat 64 (24 * jOf g)) 24 :=
    born_apart (by decide) (by decide) hnw8 hborn8 hwb
  -- `eq[s]` and the output's entry: in apart blocks.
  have hs1 := hI.one
  have hsl := hI.sle
  have h68 : Apart (g 33) 24 (g 37) 24 := by
    rw [hI.g33, h37]
    exact Apart.sub hL.apart (Run.block hL.run List.mem_cons_self).2.1
      (Run.block hL.run (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
      (by unfold segOf; omega) (by omega) (by decide) (by decide)
  refine .done _ (.inr (hA.nextF (σ := []) (B := cC) hm hpc ok_wI.1 ?_ ?_
    (bounds_table hpre rfl rfl hL'.labs)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wI.2 h))
      fun h ↦ .inr h) ⟨⟨hL', hI, Outs.keep hpre hO hL hso fun _ h ↦ h⟩, hjw, he0⟩))
  · -- The weight (region 7) and the output's entry (region 8) are new.
    show Fresh2 m0 st'.data (Out S σ D m0) cC g 7
    intro r hr b n hb
    rw [Cut.regions_get] at hb
    have hr9 : r < 9 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp [cC, baseRs]; omega)] at hb
      cases hb
    have hrs : ∀ r2 < 6, ∀ b2 n2, (cC.toCut.regions (gOf [] (iC.envAt k g st.data)))[r2]? =
        some (b2, n2) → ((({ cC.toCut with rs := baseRs } : Cut).regions g)[r2]? = some (b2, n2)) :=
      fun r2 hr2 b2 n2 h ↦ by rw [← regions_prefix (B := cC.toCut) rfl hr2]; exact h
    interval_cases r <;>
      simp only [cC, baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb
    · -- The weight: the claim's buffer, no outer memory.
      rw [h36]
      have hnw7 : NoWrap (wp + BitVec.ofNat 64 (24 * jOf g)) 24 := by
        unfold NoWrap
        rw [toNat_add_of_lt (by omega)]
        omega
      refine ⟨fun i hi ↦ hk0 _ (fun h ↦ (hwb i hi).2 (h.elim .inl fun h ↦ .inr (.inr (oldLine_d hpre h)))) (hwb i hi).1, hnw7, fun r2 b2 n2 hne hb2 hro ↦ ?_,
        fun _ i hi ↦ (hwb i hi).2, fun h ↦ absurd h (by decide)⟩
      rw [Cut.regions_get] at hb2
      have hr2 : r2 < 9 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp [cC, baseRs]; omega)] at hb2
        cases hb2
      interval_cases r2 <;>
        simp only [cC, baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2 <;>
        obtain ⟨rfl, rfl⟩ := hb2 <;>
        try exact absurd hro (by decide)
      · show Apart _ _ (g 17) 136
        rw [h17]
        exact Apart.symm' (Area.apart_frame hpre hpre.weightsA (by decide) hj24)
      · show Apart _ _ (g 5) 24
        rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
        have := out_weights_apart hpre (by omega)
        have hsub := Apart.sub this hpre.out.2.1 hpre.weightsA.2.1 (o1 := 0) (n1 := 24)
          (o2 := 24 * jOf g)
          (m2 := 24) (by omega) hj24 (by decide) (by decide)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsub
        exact Apart.symm' hsub
      · show Apart _ _ (g 37) 24
        rw [h37]
        exact Apart.symm' hw8
    · -- The output's entry: born in the output's block.
      rw [h37]
      refine ⟨hmap8, hnw8, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd (by decide) h,
        fun _ i hi ↦ ?_⟩
      · rw [Cut.regions_get] at hb2
        have hr2 : r2 < 9 := by
          by_contra hc
          rw [List.getElem?_eq_none (by simp [cC, baseRs]; omega)] at hb2
          cases hb2
        by_cases hr6 : r2 < 6
        · exact born_apart_base hpre rfl hA.fixed hL'.labs (by decide) hnw8 hborn8
            (hrs r2 hr6 b2 n2 (by rw [Cut.regions_get]; exact hb2))
        interval_cases r2 <;>
          simp only [cC, baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2 <;>
          obtain ⟨rfl, rfl⟩ := hb2
        · show Apart _ _ (g 33) 24
          rw [← h37]
          exact Apart.symm' h68
        · show Apart _ _ (g 36) 24
          rw [h36]
          exact hw8
        · exact absurd rfl hne
      · rcases hborn8 i hi with h | h | h
        · exact .inl (.inl h)
        · exact .inr (Option.isNone_iff_eq_none.mp h)
        · exact .inl (.inr (.inr h))
  · -- The aliases: the weight's and the output entry's addresses.
    show ∀ q ∈ cC.aliases, Sym.eval (cC.envAt k g st'.data) q.1 =
      (cC.envAt k g st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2
    intro q hq
    simp only [cC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g 31 + g 35 = g 36 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hI.g36]
    · show g 30 + g 35 = g 37 + BitVec.ofInt 64 16
      rw [← hI.g37]
      rfl

/-- **The aliases of the cuts past the bound checks** (`cC`, `aC`, `bC`): the weight's and the
output entry's addresses. -/
theorem aliases_of {B : Cut2} (hB : B.aliases = cC.aliases) (hrs : B.rs = cC.rs)
    {g : Nat → BitVec 64} (hI : SegI sh c wp first count g) {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) =
      (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb : ∀ r x n, cC.rs[r]? = some (x, n) → (B.envAt k g d).base r = g x := fun r x n h ↦
    Env.base_eq (env := B.envAt k g d) (n := n) (by
      show (B.toCut.regions g)[r]? = _
      rw [Cut.regions_get, hrs, h]; rfl)
  intro q hq
  rw [hB] at hq
  simp only [cC, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show g 31 + g 35 = (B.envAt k g d).base 7 + BitVec.ofInt 64 0
    rw [hb 7 36 24 rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hI.g36]
  · show g 30 + g 35 = (B.envAt k g d).base 8 + BitVec.ofInt 64 16
    rw [hb 8 37 24 rfl, ← hI.g37]
    rfl

/-- **Past the bound checks to the first `vpshufb`**: the factors `eq[s]`, `weights[j]` loaded,
the products named. -/
theorem edgeC (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) cC
      (PC rt S σ X lines D m0 sh c wp first count) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k m0 frameBytes (Out S σ D m0) (Hb sh) aC
        (PA k rt S σ X lines D m0 sh c wp first count) g' st' (rtRel (SwRel σ X lines)) ∧
        ∀ j < 38, g' j = g j) st := by
  have hP := hA.p
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  refine At2.walk hp hA wC ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hso : SameOutside st.data.dmem st'.data.dmem (Fr m0) :=
    (hm.sameOutside_within hA.wf (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wC.1)).mono
      fun a h ↦ lim0_fr (A := cC) rfl hA.fixed hT' h
  have hk := hm.kept_ro hA.wf
  have hkeep : ∀ j < 38, gOf σA (cC.envAt k g st.data) j = g j := fun j hj ↦
    gOf_keep fun q hq he ↦ by
      rw [σA_eq] at hq
      simp only [σAx, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only at he <;> omega
  have hPC' := PC.step hpre hP hkeep hk hm.df hso fun _ h ↦ h
  -- The factors' limbs at `cC` and at `aC`.
  set ec := cC.envAt k g st.data with hec
  set g' := gOf σA ec with hg'
  have hgv : ∀ j v, σAx.lookup j = some v → g' j = v.eval ec := fun j v h ↦ by
    rw [hg', σA_eq]; exact gOf_given h
  have hb6 : ∀ (B : Cut2) (gg : Nat → BitVec 64) (dd : MachineData), B.rs = cC.rs →
      (B.envAt k gg dd).base 6 = gg 33 := fun B gg dd hrs ↦
    Env.base_eq (env := B.envAt k gg dd) (n := 24) (by
      show (B.toCut.regions gg)[6]? = _
      rw [Cut.regions_get, hrs]; rfl)
  have hb7 : ∀ (B : Cut2) (gg : Nat → BitVec 64) (dd : MachineData), B.rs = cC.rs →
      (B.envAt k gg dd).base 7 = gg 36 := fun B gg dd hrs ↦
    Env.base_eq (env := B.envAt k gg dd) (n := 24) (by
      show (B.toCut.regions gg)[7]? = _
      rw [Cut.regions_get, hrs]; rfl)
  have hP0 := loads_of_eAt (env := ec) (r := 6) (by rw [hb6 cC g _ rfl]; exact hP.1.eqS_at)
  have hX0 := loads_of_eAt (env := ec) (r := 7) (by rw [hb7 cC g _ rfl]; exact hP.wJ_at hpre)
  have hP1 := loads_of_eAt (env := aC.envAt k g' st'.data) (r := 6)
    (by rw [hb6 aC g' _ rfl]; exact hPC'.1.eqS_at)
  have hX1 := loads_of_eAt (env := aC.envAt k g' st'.data) (r := 7)
    (by rw [hb7 aC g' _ rfl]; exact hPC'.wJ_at hpre)
  have heqS : eqS sh c g' = eqS sh c g := by simp only [eqS, segOf, hkeep 28 (by decide)]
  have hwJ : wJ c g' = wJ c g := by simp only [wJ, jOf, hkeep 34 (by decide)]
  have e38 := hgv 38 _ rfl
  have e39 := hgv 39 _ rfl
  have e40 := hgv 40 _ rfl
  have e41 := hgv 41 _ rfl
  have e42 := hgv 42 _ rfl
  have e43 := hgv 43 _ rfl
  have hpl : pV (aC.envAt k g' st'.data) = pL ec := by
    show (⟨g' 38, g' 39, g' 40⟩ : F192) = _
    rw [e38, e39, e40]; rfl
  have hxl : xV (aC.envAt k g' st'.data) = xL ec := by
    show (⟨g' 41, g' 42, g' 43⟩ : F192) = _
    rw [e41, e42, e43]; rfl
  refine .done _ ⟨g', hA.nextF (B := aC) hm hpc ok_wC.1 (fresh2_none (Nat.le_of_eq rfl))
    (aliases_of rfl rfl hPC'.1.2.1) (bounds_table hpre rfl rfl hPC'.1.1.labs)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wC.2 h))
      fun h ↦ .inr (hb_keep (hkeep 25 (by decide)) h)) ⟨hPC', ?_, ?_, ?_⟩, hkeep⟩
  · rw [hpl, heqS]
    show (⟨(ldP 0).eval ec, (ldP 8).eval ec, (ldP 16).eval ec⟩ : F192) = _
    simp only [ldP]
    rw [hP0.1, hP0.2.1, hP0.2.2]
  · rw [hxl, hwJ]
    show (⟨(ldX 0).eval ec, (ldX 8).eval ec, (ldX 16).eval ec⟩ : F192) = _
    simp only [ldX]
    rw [hX0.1, hX0.2.1, hX0.2.2]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (ldP 0).eval _ = g' 38
      rw [e38]
      simp only [ldP]
      rw [hP1.1, hP0.1, heqS]
    · show (ldX 0).eval _ = g' 41
      rw [e41]
      simp only [ldX]
      rw [hX1.1, hX0.1, hwJ]
    · show g' 44 = lo64 (BitVec.clmul (g' 38) (g' 41))
      rw [hgv 44 _ rfl, eval_cl_lo, e38, e41]
    · show g' 45 = hi64 (BitVec.clmul (g' 38) (g' 41))
      rw [hgv 45 _ rfl, eval_cl_hi, e38, e41]
    · show g' 46 = lo64 (BitVec.clmul (g' 39) (g' 42))
      rw [hgv 46 _ rfl, eval_cl_lo, e39, e42]
    · show g' 47 = hi64 (BitVec.clmul (g' 39) (g' 42))
      rw [hgv 47 _ rfl, eval_cl_hi, e39, e42]
    · show g' 48 = _
      rw [hgv 48 _ rfl, eval_d2L_lo, ← hpl, ← hxl]
    · show g' 49 = _
      rw [hgv 49 _ rfl, eval_d2L_hi, ← hpl, ← hxl]
    · show g' 56 = g' 49 >>> 60
      rw [hgv 56 _ rfl, hgv 49 _ rfl, eval_maskOf]

/-- **From the first `vpshufb` to the second**: `c_2` and `d_0`'s, `d_1`'s qwords named. -/
theorem edgeA (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) aC
      (PA k rt S σ X lines D m0 sh c wp first count) g
      st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k m0 frameBytes (Out S σ D m0) (Hb sh) bC
        (PB k rt S σ X lines D m0 sh c wp first count) g' st' (rtRel (SwRel σ X lines)) ∧
        ∀ j < 38, g' j = g j) st := by
  obtain ⟨hPC, hp0, hx0, hAV⟩ := hA.p
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  refine At2.walk hp hA wA ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hso : SameOutside st.data.dmem st'.data.dmem (Fr m0) :=
    (hm.sameOutside_within hA.wf (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wA.1)).mono
      fun a h ↦ lim0_fr (A := aC) rfl hA.fixed hT' h
  have hk := hm.kept_ro hA.wf
  set ea := aC.envAt k g st.data with hea
  set g' := gOf σB ea with hg'
  have hkeep : ∀ j, j < 50 ∨ 54 < j → g' j = g j := fun j hj ↦
    gOf_keep fun q hq he ↦ by
      rw [σB_eq] at hq
      simp only [σBx, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at he <;> omega
  have hgv : ∀ j v, σBx.lookup j = some v → g' j = v.eval ea := fun j v h ↦ by
    rw [hg', σB_eq]; exact gOf_given h
  have hPC' := PC.step hpre hPC (fun j hj ↦ hkeep j (by omega)) hk hm.df hso fun _ h ↦ h
  have heqS : eqS sh c g' = eqS sh c g := by simp only [eqS, segOf, hkeep 28 (by decide)]
  have hwJ : wJ c g' = wJ c g := by simp only [wJ, jOf, hkeep 34 (by decide)]
  have hpv : pV (bC.envAt k g' st'.data) = pV ea := by
    show (⟨g' 38, g' 39, g' 40⟩ : F192) = ⟨g 38, g 39, g 40⟩
    rw [hkeep 38 (by decide), hkeep 39 (by decide), hkeep 40 (by decide)]
  have hxv : xV (bC.envAt k g' st'.data) = xV ea := by
    show (⟨g' 41, g' 42, g' 43⟩ : F192) = ⟨g 41, g 42, g 43⟩
    rw [hkeep 41 (by decide), hkeep 42 (by decide), hkeep 43 (by decide)]
  refine .done _ ⟨g', hA.nextF (B := bC) hm hpc ok_wA.1 (fresh2_none (Nat.le_of_eq rfl))
    (aliases_of rfl rfl hPC'.1.2.1) (bounds_table hpre rfl rfl hPC'.1.1.labs)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wA.2 h))
      fun h ↦ .inr (hb_keep (hkeep 25 (by decide)) h))
    ⟨hPC', by rw [hpv, heqS]; exact hp0, by rw [hxv, hwJ]; exact hx0, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    fun j hj ↦ hkeep j (by omega)⟩
  · show g' 51 = _
    rw [hgv 51 _ rfl, eval_d0A_lo hAV, hpv, hxv]
  · show g' 52 = _
    rw [hgv 52 _ rfl, eval_d1A_lo hAV, hpv, hxv]
  · show g' 53 = _
    rw [hgv 53 _ rfl, eval_d0A_hi hAV, hpv, hxv]
  · show g' 54 = _
    rw [hgv 54 _ rfl, eval_d1A_hi hAV, hpv, hxv]
  · show g' 48 = _
    rw [hkeep 48 (by decide), hpv, hxv]; exact hAV.g48
  · show g' 49 = _
    rw [hkeep 49 (by decide), hpv, hxv]; exact hAV.g49
  · show g' 50 = ProverAsm.Field.reduceHalves (g' 48) (g' 49)
    rw [hgv 50 _ rfl, eval_c2S hAV, hkeep 48 (by decide), hkeep 49 (by decide)]; rfl

/-- **The store** from the second `vpshufb`: the product `eq[s] · weights[j]` at the output's entry
`1600 (first + s) + j`, the frame and that entry written. -/
theorem store_step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) bC
      (PB k rt S σ X lines D m0 sh c wp first count) g st (rtRel (SwRel σ X lines)))
    {Sx : SState} {st' : MachineState} (hm : Match (bC.envAt k g st.data) Sx st'.data)
    (hw : writesWithin Sx (lim0 ++ [(8, 0, 24)]) = true)
    (hst : ∀ o < 24,
      findWrite 8 o Sx.mem = some ([cB 0, cB 1, .var 50].getD (o / 8) (.lit 0), o % 8)) :
    Kept st.data.dmem st'.data.dmem ∧
      (∀ a, InLim (bC.envAt k g st.data) [(8, 0, 24)] a → Hb sh g a) ∧
      LoopF rt S σ X lines D m0 sh c g st'.data ∧
      Outs sh c first (segOf g) (jOf g + 1) g st'.data.dmem := by
  obtain ⟨⟨⟨hL, hI, hO⟩, hjw, he0⟩, hpv, hxv, hBV, h48, h49, h50⟩ := hA.p
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  have h37 := hI.g37_eq
  have hlen := lenOf_le hL.slotLe
  have hr8 : (bC.envAt k g st.data).regions[8]? = some (g 37, 24) := by
    show (bC.toCut.regions g)[8]? = _
    rw [Cut.regions_get]; rfl
  obtain ⟨-, hnw8, h8a, -⟩ := hL.out_sub (e := 1600 * (first + segOf g) + jOf g) (n := 24)
    (by omega)
    (by omega)
  have hnwL : (g 25).toNat + 24 * lenOf sh ≤ 2 ^ 64 :=
    (Run.block hL.run (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  have hW8 : ∀ a, InLim (bC.envAt k g st.data) [(8, 0, 24)] a →
      InRange (g 25 + BitVec.ofNat 64 (24 * (1600 * (first + segOf g) + jOf g))) 24 a :=
      fun a h ↦ by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [hr8] at hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [← h37]
    unfold NoWrap at hnw8
    rw [← h37] at hnw8
    rw [inRange_num rfl (by omega)]
    simp only at h1 h2
    omega
  have hHb : ∀ a, InRange (g 25 + BitVec.ofNat 64 (24 * (1600 * (first + segOf g) + jOf g))) 24 a →
      Hb sh g a := fun a h ↦ by
    unfold NoWrap at hnw8
    rw [inRange_num h8a (by omega)] at h
    unfold Hb
    rw [inRange_num rfl hnwL]
    omega
  have hW : ∀ a, InLim (bC.envAt k g st.data) (lim0 ++ [(8, 0, 24)]) a → Fr m0 a ∨
      InRange (g 25 + BitVec.ofNat 64 (24 * (1600 * (first + segOf g) + jOf g))) 24 a :=
      fun a h ↦ by
    rcases inLim_append.mp h with h | h
    · exact .inl (lim0_fr (A := bC) rfl hA.fixed hT' h)
    · exact .inr (hW8 a h)
  have hk := hm.kept_ro hA.wf
  have hs := (hm.sameOutside_within hA.wf hw).mono hW
  -- The stored element is the product.
  have hprod := stored_mul hBV h48 h49 (g 50) h50
  rw [hpv, hxv, mul_ofE] at hprod
  have hent : EAt st'.data.dmem (g 37) (eqS sh c g * wJ c g) :=
    entry_of_writes hm hr8 le_rfl hst fun j hj ↦ by
      interval_cases j
      · exact congrArg ProverAsm.FieldE.F192.c0 hprod
      · exact congrArg ProverAsm.FieldE.F192.c1 hprod
      · exact congrArg ProverAsm.FieldE.F192.c2 hprod
  refine ⟨hk, fun a h ↦ hHb a (hW8 a h),
    LoopF.step hpre hL (fun _ _ _ ↦ rfl) hk hm.df hs fun p hp ↦ hp.imp id (hHb p),
    Outs.store hpre hO hL he0 hs (fun _ h ↦ h) ?_⟩
  rw [← h37, swAt_store hI]
  exact hent

omit [Host] in
/-- A segment's last weight written is the next segment's start. -/
theorem swAt_next (s e : Nat) :
    swAt sh c first s 1600 e = swAt sh c first (s + 1) 0 e := by
  unfold swAt
  rw [show 1600 * (first + s) + 1600 = 1600 * (first + (s + 1)) + 0 by ring]

/-- **From the second `vpshufb`**: the product stored; the next weight's head, or past the last
weight the next segment's head, or past the last segment the end. -/
theorem edgeB (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) bC
      (PB k rt S σ X lines D m0 sh c wp first count) g
      st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) iC
        (PI rt S σ X lines D m0 sh c wp first count) g' st' (rtRel (SwRel σ X lines)) ∧ g' 28 = g 28 ∧ jOf g' = jOf g + 1) ∨
      (∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) oC
        (PO rt S σ X lines D m0 sh c wp first count) g' st' (rtRel (SwRel σ X lines)) ∧ g' 28 = g 28) ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) xC
        (PX rt S σ X lines D m0 sh c first count) g' st' (rtRel (SwRel σ X lines)))
      st := by
  have hvars : (bC.envAt k g st.data).vars = g := rfl
  obtain ⟨⟨⟨hL, hI, hO⟩, hjw, he0⟩, -⟩ := hA.p
  have hsmall := hpre.small
  have hcnt := hI.seg.lt
  have hjl := hI.jlt
  have hone := hI.one
  have h9 : g 9 = BitVec.ofNat 64 count := (hA.fixed.regs .r9).trans hpre.countR
  have hj1 : (g 34 + BitVec.ofNat 64 1).toNat = jOf g + 1 :=
    toNat_add_of_lt (by unfold jOf at hjl; omega)
  -- The frame's writes are covered at the next cut, the output's entry is the output's.
  have hcovB : ∀ {B : Cut2} {σ' : List (Nat × Sym)} {d1 : MachineData},
      (bC.dirty ++ lim0).all (covered σ' [] bC B) = true →
      (∀ a, InLim (bC.envAt k g st.data) [(8, 0, 24)] a → Hb sh g a) →
      gOf σ' (bC.envAt k g st.data) 25 = g 25 →
      ∀ a, InLim (bC.envAt k g st.data) (bC.dirty ++ (lim0 ++ [(8, 0, 24)])) a ∨ Hb sh g a →
        InLim (B.envAt k (gOf σ' (bC.envAt k g st.data)) d1) B.dirty a ∨
          Hb sh (gOf σ' (bC.envAt k g st.data)) a := by
    intro B σ' d1 hcv hH h25 a h
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (inLim_append.mpr (.inl h)))
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (inLim_append.mpr (.inr h)))
        · exact .inr (hb_keep h25 (hH a h))
    · exact .inr (hb_keep h25 h)
  have hLg : ∀ {g' : Nat → BitVec 64} {d : MachineData}, (∀ j, 18 ≤ j → j ≤ 25 → g' j = g j) →
      LoopF rt S σ X lines D m0 sh c g d → LoopF rt S σ X lines D m0 sh c g' d := fun hg h ↦
    LoopF.step hpre h hg (fun _ h ↦ h) rfl (Wk := fun _ ↦ False) (fun _ _ ↦ rfl) fun _ h ↦ h.elim
  refine At2.walk hp hA wB ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The next weight.
    have hc1 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, BinOp.apply, ext_W64,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hc1
    have hne : jOf g + 1 ≠ 1600 := fun h ↦ hc1 (BitVec.eq_of_toNat_eq (by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hj1, h]; rfl))
    obtain ⟨hk, hH8, hL', hO'⟩ := store_step hpre hA hm
      (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wB_next.1) fun o ho ↦ (wB_store o ho).1
    have hkeep : ∀ j, j < 34 ∨ 37 < j → (gOf σI (bC.envAt k g st.data)) j = g j := fun j hj ↦
      gOf_keep fun q hq he ↦ by
        simp only [σI, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> simp only at he <;> omega
    have hr12v : (regOf wB.S0 .r12).eval (bC.envAt k g st.data) = BitVec.ofNat 64 24 + g 35 := by
      rw [ok_wB_regs.1]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have g34 : (gOf σI (bC.envAt k g st.data)) 34 = g 34 + BitVec.ofNat 64 1 := by
      rw [gOf_given (σ := σI) rfl]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have g35 : (gOf σI (bC.envAt k g st.data)) 35 =
        (regOf wB.S0 .r12).eval (bC.envAt k g st.data) := gOf_given (σ := σI) rfl
    have g36 : (gOf σI (bC.envAt k g st.data)) 36 =
        g 31 + (regOf wB.S0 .r12).eval (bC.envAt k g st.data) := by
      rw [gOf_given (σ := σI) rfl]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have g37 : (gOf σI (bC.envAt k g st.data)) 37 =
        g 30 + ((regOf wB.S0 .r12).eval (bC.envAt k g st.data) +
          BitVec.ofNat 64 (2 ^ 64 - 16)) := by
      rw [gOf_given (σ := σI) rfl]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have hjn : jOf (gOf σI (bC.envAt k g st.data)) = jOf g + 1 := by unfold jOf; rw [g34, hj1]
    have hsg : segOf (gOf σI (bC.envAt k g st.data)) = segOf g := by
      unfold segOf; rw [hkeep 28 (by omega)]
    have hL'' := hLg (fun j h1 h2 ↦ hkeep j (by omega)) hL'
    obtain ⟨-, ⟨lt, g29, g30, g31, g32⟩, sle, -, -, g35o, g33, -, -⟩ := hI
    refine .done _ (.inl ⟨(gOf σI (bC.envAt k g st.data)), hA.nextF (B := iC) hm hpc ok_wB_next.1
      (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq ↦ by cases hq) (bounds_table hpre rfl rfl hL''.labs)
      (hcovB ok_wB_next.2 hH8 (hkeep 25 (by omega))) ⟨hL'', ?_, ?_⟩, hkeep 28 (by omega), hjn⟩)
    · refine ⟨by rw [hkeep 28 (by omega)]; exact hone, ⟨by rw [hsg]; exact lt, ?_, ?_, ?_, ?_⟩,
        by rw [hkeep 28 (by omega)]; exact sle, by rw [hjn]; omega, by rw [hjn]; omega, ?_, ?_, ?_,
        ?_⟩
      · rw [hkeep 29 (by omega), hsg]; exact g29
      · rw [hkeep 30 (by omega), hkeep 25 (by omega), hsg]; exact g30
      · rw [hkeep 31 (by omega)]; exact g31
      · rw [hkeep 32 (by omega)]; exact g32
      · rw [g35, hr12v, g35o, hjn, ← BitVec.ofNat_add]; congr 1; ring
      · rw [hkeep 33 (by omega), hkeep 22 (by omega), hsg]; exact g33
      · rw [g36, g35, hkeep 31 (by omega)]
      · rw [g37, g35, hkeep 30 (by omega), BitVec.add_assoc, BitVec.add_assoc,
          show BitVec.ofNat 64 (2 ^ 64 - 16) + 16#64 = 0#64 by decide, BitVec.add_zero]
    · unfold Outs at hO' ⊢
      simp only [segOf, jOf] at hsg hjn ⊢
      rw [hsg, hjn, hkeep 25 (by omega)]
      exact hO'
  · -- The next segment.
    have hc1 := hc.1
    have hc2 := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, BinOp.apply, ext_W64,
      Bool.not_eq_true', Bool.not_eq_false', beq_eq_false_iff_ne, beq_iff_eq] at hc1 hc2
    have hlast : jOf g + 1 = 1600 := by
      have := congrArg BitVec.toNat hc2
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hj1] at this
      exact this
    have hsc : (g 28).toNat ≠ count := fun h ↦ hc1 (by
      rw [h9]; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    obtain ⟨hk, hH8, hL', hO'⟩ := store_step hpre hA hm
      (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wB_seg.1) fun o ho ↦ (wB_store o ho).2
    have hkeep : ∀ j, j ≠ 29 → j ≠ 30 → (gOf σO (bC.envAt k g st.data)) j = g j := fun j h1 h2 ↦
      gOf_keep fun q hq he ↦ by
        simp only [σO, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact h1 he.symm
        · exact h2 he.symm
    have g29' : (gOf σO (bC.envAt k g st.data)) 29 = BitVec.ofNat 64 1600 + g 29 := by
      rw [gOf_given (σ := σO) rfl, ok_wB_regs.2.1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have g30' : (gOf σO (bC.envAt k g st.data)) 30 = BitVec.ofNat 64 38400 + g 30 := by
      rw [gOf_given (σ := σO) rfl, ok_wB_regs.2.2]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have hL'' := hLg (fun j h1 h2 ↦ hkeep j (by omega) (by omega)) hL'
    obtain ⟨-, ⟨lt, g29, g30, g31, g32⟩, sle, -, -, -, -, -, -⟩ := hI
    have h28 : (gOf σO (bC.envAt k g st.data)) 28 = g 28 := hkeep 28 (by omega) (by omega)
    refine .done _ (.inr (.inl ⟨(gOf σO (bC.envAt k g st.data)),
      hA.nextF (B := oC) hm hpc ok_wB_seg.1 (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq ↦ by cases hq) (bounds_table hpre rfl rfl hL''.labs)
      (hcovB ok_wB_seg.2 hH8 (hkeep 25 (by omega) (by omega))) ⟨hL'', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
      h28⟩))
    · rw [h28]; unfold segOf at lt; omega
    · rw [g29', g29, h28, ← BitVec.ofNat_add]; congr 1; unfold segOf; omega
    · rw [g30', g30, h28, hkeep 25 (by omega) (by omega), BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
      unfold segOf
      omega
    · rw [hkeep 31 (by omega) (by omega)]; exact g31
    · rw [hkeep 32 (by omega) (by omega)]; exact g32
    · rw [h28]; exact sle
    · intro e he
      rw [h28, hkeep 25 (by omega) (by omega),
        show (g 28).toNat = segOf g + 1 by unfold segOf; omega, ← swAt_next, ← hlast]
      exact hO' e he
  · -- The end.
    have hc1 := hc.1
    have hc2 := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, BinOp.apply, ext_W64,
      Bool.not_eq_false', beq_iff_eq] at hc1 hc2
    have hlast : jOf g + 1 = 1600 := by
      have := congrArg BitVec.toNat hc2
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hj1] at this
      exact this
    have hsc : (g 28).toNat = count := by
      have := congrArg BitVec.toNat hc1
      rw [h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    obtain ⟨hk, hH8, hL', hO'⟩ := store_step hpre hA hm
      (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wB_out.1) fun o ho ↦ (wB_store o ho).2
    refine .done _ (.inr (.inr ⟨_, hA.nextF (σ := []) (B := xC) hm hpc ok_wB_out.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (hcovB ok_wB_out.2 hH8 rfl) ⟨hL', fun e he ↦ ?_⟩⟩))
    rw [show count = segOf g + 1 by unfold segOf; omega, ← swAt_next, ← hlast]
    exact hO' e he

/-! ## The loop -/

/-- The segments' cuts: the segment's head, the weights' head, past the checks, before each
`vpshufb`. -/
def nodeS : Nat → Cut2
  | 0 => oC
  | 1 => iC
  | 2 => cC
  | 3 => aC
  | _ => bC

/-- The facts at each cut. -/
def factS (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (wp : BitVec 64) (first count : Nat) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PO rt S σ X lines D m0 sh c wp first count
  | 1 => PI rt S σ X lines D m0 sh c wp first count
  | 2 => PC rt S σ X lines D m0 sh c wp first count
  | 3 => PA k rt S σ X lines D m0 sh c wp first count
  | _ => PB k rt S σ X lines D m0 sh c wp first count

/-- The measure: `8000` per segment left, `4` per weight left, one per cut. -/
def μS (count : Nat) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  match j with
  | 0 => (count - (g 28).toNat) * 8000
  | 1 => (count - (g 28).toNat) * 8000 + 4 * (1600 - (g 34).toNat) + 3
  | 2 => (count - (g 28).toNat) * 8000 + 4 * (1600 - (g 34).toNat) + 2
  | 3 => (count - (g 28).toNat) * 8000 + 4 * (1600 - (g 34).toNat) + 1
  | _ => (count - (g 28).toNat) * 8000 + 4 * (1600 - (g 34).toNat)

/-- **The segments**: from the first segment's head, a stop or the end with the output's `count`
segments written. -/
theorem segs_spec (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) oC
      (PO rt S σ X lines D m0 sh c wp first count) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) xC
        (PX rt S σ X lines D m0 sh c first count) g' st' (rtRel (SwRel σ X lines)))
      st := by
  refine Cfg.spec2 nodeS (fun _ ↦ Hb sh) (factS k rt S σ X lines D m0 sh c wp first count)
    (μS count)
    (fun j g st h ↦ ?_) (j := 0) hA
  match j, h with
  | 0, h =>
    have hlt := h.p.2.1.lt
    exact (edgeO hpre hp h).mono fun _ h' ↦ h'.elim (fun h ↦ .inl (.inl h))
      fun ⟨g', h', h28⟩ ↦ .inr ⟨1, g', h', by
      have := h'.p.2.1.jlt
      simp only [μS, h28]
      omega⟩
  | 1, h =>
    have hI := h.p.2.1
    have := hI.seg.lt
    have := hI.one
    have := hI.jlt
    exact (edgeI hpre hp h).mono fun _ h' ↦ h'.elim (fun h ↦ .inl (.inl h))
      fun h' ↦ .inr ⟨2, g, h', by
      simp only [μS]; omega⟩
  | 2, h =>
    exact (edgeC hpre hp h).mono fun _ ⟨g', h', hk⟩ ↦ .inr ⟨3, g', h', by
      simp only [μS, hk 28 (by decide), hk 34 (by decide)]; omega⟩
  | 3, h =>
    exact (edgeA hpre hp h).mono fun _ ⟨g', h', hk⟩ ↦ .inr ⟨4, g', h', by
      simp only [μS, hk 28 (by decide), hk 34 (by decide)]; omega⟩
  | n + 4, h =>
    have hI := h.p.1.1.2.1
    have := hI.seg.lt
    have := hI.one
    have := hI.jlt
    refine (edgeB hpre hp h).mono fun _ h' ↦ ?_
    rcases h' with ⟨g', h', h28, hj⟩ | ⟨g', h', h28⟩ | h'
    · exact .inr ⟨1, g', h', by
        unfold jOf at hj
        simp only [μS, h28, hj]
        unfold jOf segOf at *
        omega⟩
    · exact .inr ⟨0, g', h', by
        simp only [μS, h28]
        unfold jOf segOf at *
        omega⟩
    · exact .inl (.inr h')

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
