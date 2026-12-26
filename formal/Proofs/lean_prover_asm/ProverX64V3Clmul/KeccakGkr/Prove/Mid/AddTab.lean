module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Calls
public import ProverX64V3Clmul.KeccakGkr.Prove.Steps

/-!
# `Witness::prove`'s cuts with the reduction table (`tableE`): the edges into them (x86-64)

From `c1598` to `c1610` the cuts carry the reduction table `.LCPI220_0` as their region `8`
(`tableE`: ghost `93`, `16` bytes, read-only, `16`-aligned), over the entry's eight regions.

- `regions_preTab`: a cut whose first eight regions are the entry's, labels the entry's, has the
  entry's regions there;
- `tab_apart`: the table is apart from the entry's writable regions (frame, opening, transcript):
  its bytes are read bytes;
- `fresh_tab`: such a cut is fresh from region `8` on once ghost `93` is the table's address;
- `edge_stepTab`: `edge_step` into such a cut.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Host] {k : Nat} {c : Call}

/-- **A cut over the entry's first eight regions** (and the entry's labels) has the entry's regions
there. -/
theorem regions_preTab {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : ∀ r < 8, A.rs[r]? = rs0[r]?)
    (hl : A.labels = entryC.labels) {r : Nat} (hr : r < 8) :
    (A.regions g)[r]? = (entryC.regions (gE c))[r]? := by
  have hlab : ∀ l r, entryC.labels.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec := fun l r h ↦
    hA.m.labels l r (by show A.labels.lookup l = _; rw [hl]; exact h)
  have hb : ∀ r j n, r < 8 → rs0[r]? = some (j, n) → (A.envAt k g st.data).base r = g j :=
    fun r j n hr h ↦ by
      rw [Env.base_eq (b := g j) (n := n)]
      show (A.regions g)[r]? = _
      rw [Cut.regions_get, hrs r hr, h]
      rfl
  have h18 := (hb 5 18 8 (by decide) rfl).symm.trans
    (hlab (gotLabel "malloc") 5 (by rw [entryLabels_eq]; rfl))
  have h19 := (hb 6 19 8 (by decide) rfl).symm.trans
    (hlab (gotLabel "memcpy") 6 (by rw [entryLabels_eq]; rfl))
  have h20 := (hb 7 20 8 (by decide) rfl).symm.trans
    (hlab (gotLabel "free") 7 (by rw [entryLabels_eq]; rfl))
  rw [Cut.regions_get, Cut.regions_get, hrs r hr, show entryC.rs = rs0 from rfl, rs0_eq]
  match r, hr with
  | 0, _ => show some (g 17, 2016) = some (gE c 17, 2016); rw [hA.fixed.base_eq]; rfl
  | 1, _ => show some (g Reg64.rdi.idx, 48) = some (gE c Reg64.rdi.idx, 48); rw [hA.fixed.regs]; rfl
  | 2, _ => show some (g Reg64.rsi.idx, 88) = some (gE c Reg64.rsi.idx, 88); rw [hA.fixed.regs]; rfl
  | 3, _ =>
    show some (g Reg64.rdx.idx, 288) = some (gE c Reg64.rdx.idx, 288); rw [hA.fixed.regs]; rfl
  | 4, _ => show some (g Reg64.r9.idx, 96) = some (gE c Reg64.r9.idx, 96); rw [hA.fixed.regs]; rfl
  | 5, _ => show some (g 18, 8) = some (gE c 18, 8); rw [h18]; rfl
  | 6, _ => show some (g 19, 8) = some (gE c 19, 8); rw [h19]; rfl
  | 7, _ => show some (g 20, 8) = some (gE c 20, 8); rw [h20]; rfl

/-- **The reduction table is apart from the entry's writable regions**: its bytes are read bytes,
none of the frame's, the opening's or the transcript's. -/
theorem tab_apart (he : Entry c) {r : Nat} {b : BitVec 64} {n : Nat} (hro : r ∉ entryC.ro)
    (hr : (entryC.regions (gE c))[r]? = some (b, n)) : Apart (addrOf redLabel) 16 b n := by
  have hrd : ∀ i, InRange (addrOf redLabel) 16 (b + BitVec.ofNat 64 i) →
      c.Rd (b + BitVec.ofNat 64 i) := fun i hin ↦ by
    obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    rw [he']
    exact he.t220.1.2.2 j hj
  rw [entry_regions] at hr
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  match r, hr with
  | 0, hr =>
    cases hr
    exact apart_of_bytes (by decide) (by decide) fun i hi hin ↦
      (he.rd _ (hrd i hin)).2.1 (he.stack_of_frame (inRange_of_lt _ hi))
  | 1, hr =>
    cases hr
    exact apart_of_bytes (by decide) (by decide) fun i hi hin ↦
      (he.rd _ (hrd i hin)).2.2.1 (inRange_of_lt _ hi)
  | 3, hr =>
    cases hr
    exact apart_of_bytes (by decide) (by decide) fun i hi hin ↦
      (he.rd _ (hrd i hin)).2.2.2.1 (inRange_of_lt _ hi)
  | 2, _ => exact absurd (by decide) hro'
  | 4, _ => exact absurd (by decide) hro'
  | 5, _ => exact absurd (by decide) hro'
  | 6, _ => exact absurd (by decide) hro'
  | 7, _ => exact absurd (by decide) hro'
  | _ + 8, hr => simp at hr

/-- **A cut with the table as region `8`** over the entry's regions, ghost `93` the table's
address: fresh from region `8` on. -/
theorem fresh_tab (he : Entry c) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : KeptRel (rtRel (RelC c)) c.m0.dmem d.dmem) (hrs : B.rs = rs0 ++ [(93, 16)]) (hro : B.ro = entryC.ro ++ [8])
    (hborn : B.born = []) (hpre : ∀ r < 8, (B.regions g')[r]? = (entryC.regions (gE c))[r]?)
    (h93 : g' 93 = addrOf redLabel) : Fresh2 c.m0 d (Out c) B g' 8 := by
  have hnone : ∀ r, 8 < r → (B.regions g')[r]? = none := fun r hr ↦ by
    rw [Cut.regions_get, hrs, rs0_eq, List.getElem?_eq_none (by simp; omega)]
    rfl
  intro r hr b n hb
  rcases Nat.lt_or_eq_of_le hr with hr | rfl
  · rw [hnone r hr] at hb; cases hb
  have hb8 : (B.regions g')[8]? = some (addrOf redLabel, 16) := by
    rw [Cut.regions_get, hrs, rs0_eq, ← h93]
    rfl
  rw [hb8] at hb
  cases hb
  refine ⟨fun i hi ↦ hk.getRt (he.rd_not_rel (red_rd he hi).1) (red_rd he hi).2, he.t220.1.2.1, fun r2 b2 n2 hne hr2 hro2 ↦ ?_,
    fun _ i hi ho ↦ rd_notOutT he (red_rd he hi).1 (.inl ho),
    fun h ↦ by rw [hborn] at h; cases h⟩
  have hr2' : r2 < 8 := by
    by_contra h
    rw [hnone r2 (by omega)] at hr2
    cases hr2
  rw [hpre r2 hr2'] at hr2
  have hro2' : r2 ∉ entryC.ro := by
    rcases hro2 with h | h
    · exact absurd (by rw [hro]; simp) h
    · exact fun h' ↦ h (by rw [hro]; exact List.mem_append_left _ h')
  exact tab_apart he hro2' hr2

/-- **A leaf at a cut with the table as region `8`** (`tableE` of a cut over the entry's regions)
from a walk over the entry's frame, its writes in the frame, ghost `93` the table's address: `B`'s
facts from memory kept but on the stack. -/
theorem edge_stepTab (he : Entry c) {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    (hAp : ∀ r < 8, A.rs[r]? = rs0[r]?) (hAl : A.labels = entryC.labels)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hW : writesWithin S lim0 = true) (hok : edgeOkF 18 σ A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σ [] A B) = true)
    (hσ : ∀ q ∈ σ, 21 ≤ q.1)
    (hrs : B.rs = rs0 ++ [(93, 16)]) (hro : B.ro = entryC.ro ++ [8]) (hborn : B.born = [])
    (hBal : B.aliases = []) (hBbd : B.bounds = [alignFact 0 16, alignFact 8 16])
    (h93 : gOf σ (A.envAt k g st.data) 93 = addrOf redLabel)
    (hP : Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (fun p ↦ scratchRet c.m0 c.n p) →
      st'.data.df = st.data.df → PB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  have hb0 := region0 hA hA0
  set g' := gOf σ (A.envAt k g st.data) with hg'
  have hkeep : ∀ j, j ≤ 20 → g' j = g j := fun j hj ↦
    gOf_keep fun q hq h ↦ by have := hσ q hq; omega
  have hsmall : ∀ p ∈ rs0, p.1 ≤ 20 := by rw [rs0_eq]; decide
  have hpre : ∀ r < 8, (B.regions g')[r]? = (entryC.regions (gE c))[r]? := fun r hr ↦ by
    rw [← regions_preTab hA hAp hAl hr, Cut.regions_get, Cut.regions_get, hAp r hr, hrs,
      List.getElem?_append_left (by rw [rs0_eq]; simp; omega)]
    cases h : rs0[r]? with
    | none => rfl
    | some p => simp only [Option.map_some, hkeep p.1 (hsmall p (List.mem_of_getElem? h))]
  have hreg : ∀ r : Nat, (B.envAt k g' st'.data).regions[r]? = (B.regions g')[r]? := fun _ ↦ rfl
  have h0 : (B.envAt k g' st'.data).regions[0]? = some (c.base, 2016) := by
    rw [hreg, hpre 0 (by decide), entry_regions]; rfl
  have h8 : (B.envAt k g' st'.data).regions[8]? = some (addrOf redLabel, 16) := by
    rw [hreg, Cut.regions_get, hrs, rs0_eq, ← h93]
    rfl
  refine At2.nextF (H' := NoH) hA hm hpc hok
    (fresh_tab he (hA.kept.trans (hm.kept_ro hA.wf)) hrs hro hborn hpre h93)
    (fun q hq ↦ by rw [hBal] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcv fun a h ↦ h)
    (hP (hm.kept_ro hA.wf) ((hm.sameOutside_within hA.wf hW).mono fun p hp ↦
      lim0_stack he hb0 hp) hm.df)
  rw [hBbd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact align0 he h0
  · show (BinOp.apply .and .W64 ((Sym.ptr 8 ((0 : Nat) : Int)).eval (B.envAt k g' st'.data))
      (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr h8 0, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      he.t220.2]
    decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
