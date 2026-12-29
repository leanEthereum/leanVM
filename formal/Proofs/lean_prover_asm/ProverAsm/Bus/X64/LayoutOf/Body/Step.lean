module

public import ProverAsm.Bus.X64.LayoutOf.Body.Held
import ProverAsm.Heavy

/-!
# `layout_of`'s body: from cut to cut

`AtB A bx P g st`: the machine is at the cut `A`, whose regions from `nb` on are the blocks that the code writes at the
moment, and the state is `Held` with the closed blocks `bx`. The rules:

- `AtB.leaf`: the state after a walk's leaf;
- `AtB.edge`: a leaf at a cut;
- `AtB.call`: a call, through the callee's contract; its run may end in a stop `Stp`.

The checks `edgeCk` and `callCk` are decided on the cuts.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr (scratch_iff inRange_num toNat_sub_of_le not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- What the body does not own: a byte that the runtime may hand out, or of the stack below the frame. -/
def Out (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  Src σ0 m0 a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a

/-- No heap memory is dirty by itself. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The blocks open at a cut: its regions from `nb` on. -/
def blks (nb : Nat) (A : Cut2) (g : Nat → BitVec 64) : List Blk := (A.regions g).drop nb

/-- **At the cut `A`**, the closed blocks `bx` holding what `P` says. -/
abbrev AtB [Host] (k nb : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (A : Cut2)
    (bx : (Nat → BitVec 64) → List Blk) (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 k m0 fsz (Out S σ0 m0) NoH A (fun g d ↦ ∃ σ, Held rt S σ0 m0 (bx g) (blks nb A g) (P g) σ d) g st
    (rtRel σ0.own)

/-! ## The checks -/

/-- A range of writes: in the frame, the result, or an open block. -/
def limOk (nb : Nat) (A : Cut2) (q : Nat × Nat × Nat) : Bool :=
  decide (q.2.2 ≤ if q.1 = 0 then fsz else if q.1 = 1 then 208 else if nb ≤ q.1 then sizeAt A.toCut q.1 else 0)

/-- The first regions are the frame and the result; the regions from `nb` on are the born ones. -/
def rsOk (nb : Nat) (A : Cut2) : Bool :=
  decide (2 ≤ nb) && decide (nb ≤ A.rs.length) && decide (A.rs[0]? = some (17, fsz + 8)) &&
    decide (A.rs[1]? = some (5, 208)) &&
    (List.range A.rs.length).all (fun r ↦ A.born.contains r == decide (nb ≤ r)) && A.born.all fun r ↦ decide (nb ≤ r)

/-- A bound that says that a fixed region is aligned. -/
def fixBound (nb : Nat) : Sym → Bool
  | .bin .and .W64 (.ptr r 0) (.lit _) => decide (r < nb)
  | _ => false

/-- The fixed regions of `B` are those of `A`, with the same bases; `fix j`: the edge keeps the ghost `j`. -/
def fixOk (nb : Nat) (A B : Cut2) (fix : Nat → Bool) : Bool :=
  decide (B.rs.take nb = A.rs.take nb) && (A.rs.take nb).all (fun q ↦ decide (0 < q.2) && fix q.1) &&
    B.bounds.all (fun q ↦ decide (q ∈ A.bounds) && fixBound nb q.1) && B.aliases.isEmpty &&
    decide ((0, 0, fsz) ∈ B.dirty) && decide ((1, 0, 208) ∈ B.dirty)

/-- The check of an edge. -/
def edgeCk (nb : Nat) (A B : Cut2) (σs : List (Nat × Sym)) (p : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  decide (nb ≤ p) && rsOk nb A && rsOk nb B && (A.dirty ++ lim).all (limOk nb A) &&
    fixOk nb A B fun j ↦ (σs.lookup j).isNone

/-- The check of a call. -/
def callCk (nb : Nat) (A B : Cut2) (σs : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (Sy : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  rsOk nb A && rsOk nb B && (A.dirty ++ lim ++ clim).all (limOk nb A) &&
    fixOk nb A B (fun j ↦ (σs.lookup j).isNone && !(exOf res resM).contains j) &&
    decide (Sy.reg .rsp = some (.ptr 0 0))

/-- **A contract whose run may end in a stop `Stp`.** -/
def SpecTo [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

end

public section

theorem Spec.to [Host] {Stp : MachineState → Prop} {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec entry P Q) : SpecTo Stp entry P Q :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ .inl h

variable [Host] {k nb p : Nat} {rt : Runtime} {S Sc lb lm : Nat} {σ0 σ : RtState} {rows : Vector Nat 6}
  {m0 : MachineData} {A B : Cut2} {bx bx' : (Nat → BitVec 64) → List Blk}
  {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
  {σs : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)}

/-! ## The regions -/

theorem AtB.base0 (hA : AtB k nb rt S σ0 m0 A bx P g st) : g 17 = base m0 := by
  unfold base
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

theorem AtB.base1 (hA : AtB k nb rt S σ0 m0 A bx P g st) : g 5 = reg m0 .rdi := hA.fixed.regs .rdi

/-- **A byte that the body writes** is the frame's, the result's or an open block's. -/
theorem AtB.range (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true) (hl : lim.all (limOk nb A) = true)
    {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) : Mine m0 a ∨ InRegions (blks nb A g) a := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨h2, -⟩, h0⟩, h1⟩, -⟩, -⟩ := hr
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [limOk, decide_eq_true_eq] at hq'
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  have hsz := sizeAt_of hb'
  have hw := hA.wf.noWrap _ _ _ hb
  have hin : q.2.2 ≤ sz → InRange b sz a := fun h ↦ (ProverX64V3Clmul.Runtime.inRange_iff hw).mpr (by omega)
  split at hq'
  · rename_i e
    rw [e, Cut.regions_get, h0] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine .inl (.inl ?_)
    rw [← hA.base0, ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  · split at hq'
    · rename_i e
      rw [e, Cut.regions_get, h1] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine .inl (.inr ?_)
      rw [← hA.base1]
      exact hin hq'
    · split at hq'
      · rename_i e
        refine .inr ⟨(b, sz), ?_, hin (hsz ▸ hq')⟩
        refine List.mem_of_getElem? (i := q.1 - nb) ?_
        rw [blks, List.getElem?_drop, show nb + (q.1 - nb) = q.1 by omega]
        exact hb'
      · omega

/-- **The state after a leaf.** -/
theorem AtB.leaf (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true)
    (hl : lim.all (limOk nb A) = true) (hw : writesWithin Sy lim = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (H : Held rt S σ0 m0 (bx g) (blks nb A g) (P g) σ st.data) :
    Held rt S σ0 m0 (bx g) (blks nb A g) (P g) σ st'.data :=
  H.leaf C (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) hm.df fun _ h ↦ hA.range hr hl h

/-- A byte of an open block. -/
theorem blks_get {r : Nat} (hr : nb ≤ r) {b : Blk} (h : (A.regions g)[r]? = some b) : b ∈ blks nb A g := by
  refine List.mem_of_getElem? (i := r - nb) ?_
  rw [blks, List.getElem?_drop, show nb + (r - nb) = r by omega]
  exact h

theorem all_append_iff {α : Type} {f : α → Bool} {l l' : List α} :
    (l ++ l').all f = true ↔ l.all f = true ∧ l'.all f = true := by
  rw [List.all_append, Bool.and_eq_true]

/-- **A fixed region** of the next cut: the same as before, not wrapping, none of its bytes outer memory. -/
theorem AtB.fixed_region (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true) {fix : Nat → Bool}
    (hf : fixOk nb A B fix = true) {g' : Nat → BitVec 64} (hg : ∀ j, fix j = true → g' j = g j) {r : Nat}
    (hrn : r < nb) : (B.regions g')[r]? = (A.regions g)[r]? ∧ ∀ b n, (A.regions g)[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, ¬ Out S σ0 m0 (b + BitVec.ofNat 64 i) := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨-, hbo⟩ := hr
  simp only [fixOk, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨ht, hs⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hget : B.rs[r]? = A.rs[r]? := by
    have := congrArg (·[r]?) ht
    simpa only [List.getElem?_take_of_lt hrn] using this
  have hmem : ∀ {q}, A.rs[r]? = some q → 0 < q.2 ∧ fix q.1 = true := fun h ↦ by
    have := List.all_eq_true.mp hs _ (List.mem_of_getElem? (i := r) (by rw [List.getElem?_take_of_lt hrn]; exact h))
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  refine ⟨?_, fun b n h ↦ ⟨?_, hA.wf.noWrap r b n h, hA.outer r b n h fun hb ↦ ?_⟩⟩
  · rw [Cut.regions_get, Cut.regions_get, hget]
    cases h : A.rs[r]? with
    | none => rfl
    | some q => rw [Option.map_some, Option.map_some, hg _ (hmem h).2]
  · rw [Cut.regions_get] at h
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (hmem hq).1
  · have := List.all_eq_true.mp hbo r hb
    simp only [decide_eq_true_eq] at this
    omega

/-- The bounds of the next cut: the alignment of fixed regions. -/
theorem AtB.fixed_bound (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true) {fix : Nat → Bool}
    (hf : fixOk nb A B fix = true) {g' : Nat → BitVec 64} (hg : ∀ j, fix j = true → g' j = g j) {d : MachineData} :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  intro q hq
  have hf' := hf
  simp only [fixOk, Bool.and_eq_true] at hf'
  obtain ⟨⟨⟨⟨-, hb⟩, -⟩, -⟩, -⟩ := hf'
  have h := List.all_eq_true.mp hb q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hqA, hfx⟩ := h
  have hbd := hA.m.bounds q.1 q.2 hqA
  unfold fixBound at hfx
  split at hfx
  · rename_i r n e
    simp only [decide_eq_true_eq] at hfx
    rw [e] at hbd ⊢
    have he : (B.envAt k g' d).base r = (A.envAt k g st.data).base r := by
      show (((B.regions g')[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
      rw [(hA.fixed_region hr hf hg hfx).1]
    simp only [Sym.eval] at hbd ⊢
    rw [he]
    exact hbd
  · cases hfx

/-- The written ranges, in the next cut. -/
theorem AtB.lim_cov (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true)
    (hrB : rsOk nb B = true) (hl : lim.all (limOk nb A) = true) {fix : Nat → Bool}
    (hf : fixOk nb A B fix = true) {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) (h5 : g' 5 = g 5) {d : MachineData}
    {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) :
    InLim (B.envAt k g' d) B.dirty a ∨ Out S σ0 m0 a := by
  obtain ⟨σ, H⟩ := hA.p
  simp only [fixOk, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨-, hd0⟩, hd1⟩ := hf
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hrB
  obtain ⟨⟨⟨⟨-, h0⟩, h1⟩, -⟩, -⟩ := hrB
  rcases hA.range hr hl ha with (h | h) | h
  · left
    obtain ⟨s1, s2, s3, s4⟩ := C.stack
    rw [inRange_num s4 (by omega)] at h
    refine ⟨_, hd0, g' 17, fsz + 8, ?_, ?_⟩
    · show (B.regions g')[0]? = _
      rw [Cut.regions_get, h0]; rfl
    · rw [h17, hA.base0, s4]
      simp only
      omega
  · left
    have hw := (C.pre.1.2.2.2.2.2.1.1 _ List.mem_cons_self).1.1
    rw [ProverX64V3Clmul.Runtime.inRange_iff hw] at h
    refine ⟨_, hd1, g' 5, 208, ?_, ?_⟩
    · show (B.regions g')[1]? = _
      rw [Cut.regions_get, h1]; rfl
    · rw [h5, hA.base1]
      simp only
      omega
  · exact .inr (.inl (H.block_byte (inRegions_append.mpr (.inr h))).2.2.2)

/-- **The new regions of a cut are blocks of the state**: fresh. -/
theorem fresh_blks (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true) (hrB : rsOk nb B = true)
    {fix : Nat → Bool} (hf : fixOk nb A B fix = true) {g' : Nat → BitVec 64} (hg : ∀ j, fix j = true → g' j = g j)
    (hp : nb ≤ p) {d : MachineData} {b' : List Blk} {Q : DataMem → Prop}
    (H : Held rt S σ0 m0 b' (blks nb B g') Q σ d) : Fresh2 m0 d (Out S σ0 m0) B g' p := by
  intro r hpr b n hb
  have hmem := blks_get (nb := nb) (hp.trans hpr) hb
  have hblk : ∀ i < n, Src σ0 m0 (b + BitVec.ofNat 64 i) := fun i hi ↦
    H.new _ (List.mem_append_right _ hmem) _ (inRange_base hi)
  obtain ⟨hmap, hnw, -, -, hpos, -⟩ := H.apart.2.2 _ (H.block (List.mem_append_right _ hmem))
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun hnb ↦ ?_, fun _ i hi ↦ .inl (.inl (hblk i hi))⟩
  · by_cases h2 : r2 < nb
    · obtain ⟨e, hfx⟩ := hA.fixed_region hr hf hg h2
      rw [e] at hb2
      obtain ⟨hn2, hw2, ho2⟩ := hfx _ _ hb2
      by_contra hc
      obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hc
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, e⟩ := addr_of_range h3 h4
      exact ho2 j hj (e ▸ .inl (hblk i hi))
    · -- two blocks
      have hpw : (blks nb B g').Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
        have := (H.live.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp H.apart.2.1
        exact (List.pairwise_append.mp (List.pairwise_append.mp this).1).2.1
      have hsym : ∀ {x y : Blk}, Apart x.1 x.2 y.1 y.2 → Apart y.1 y.2 x.1 x.2 := fun h ↦ by
        unfold Apart at h ⊢; omega
      have hget : ∀ r b, nb ≤ r → (B.regions g')[r]? = some b → (blks nb B g')[r - nb]? = some b := fun r b hr h ↦ by
        rw [blks, List.getElem?_drop, show nb + (r - nb) = r by omega]
        exact h
      have hi := hget r _ (hp.trans hpr) hb
      have hj := hget r2 _ (Nat.not_lt.mp h2) hb2
      obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
      rcases Nat.lt_or_gt_of_ne (show r - nb ≠ r2 - nb by omega) with h | h
      · have := List.pairwise_iff_getElem.mp hpw _ _ hi1 hj1 h
        rwa [hi2, hj2] at this
      · have := List.pairwise_iff_getElem.mp hpw _ _ hj1 hi1 h
        rw [hi2, hj2] at this
        exact hsym this
  · exfalso
    apply hnb
    simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hrB
    have := List.all_eq_true.mp hrB.1.2 r (List.mem_range.mpr (regions_lt hb))
    rw [decide_eq_true (hp.trans hpr), beq_iff_eq] at this
    simpa using this

/-! ## The rules -/

/-- **A leaf at a cut.** -/
theorem AtB.edge (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σs A B p Sy lim = true) (hck : edgeCk nb A B σs p lim = true)
    (hH : ∀ σ, Held rt S σ0 m0 (bx g) (blks nb A g) (P g) σ st'.data →
      Held rt S σ0 m0 (bx' (gOf σs (A.envAt k g st.data))) (blks nb B (gOf σs (A.envAt k g st.data)))
        (P' (gOf σs (A.envAt k g st.data))) σ st'.data) :
    AtB k nb rt S σ0 m0 B bx' P' (gOf σs (A.envAt k g st.data)) st' := by
  simp only [edgeCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨hp, hr⟩, hrB⟩, hl⟩, hf⟩ := hck
  obtain ⟨hld, hll⟩ := all_append_iff.mp hl
  obtain ⟨σ, H⟩ := hA.p
  have hw := hok
  simp only [edgeOk2, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfx, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩ := hw
  have H' := hH σ (hA.leaf C hr hll hw hm H)
  have hg : ∀ j, (σs.lookup j).isNone = true → gOf σs (A.envAt k g st.data) j = g j := fun j h ↦ by
    unfold gOf sv
    rw [Option.isNone_iff_eq_none.mp h]
    rfl
  have hlow : ∀ j < 18, gOf σs (A.envAt k g st.data) j = g j := fun j hj ↦ by
    unfold gOf
    rw [fixed_sv hfx hj]
    rfl
  have hal : B.aliases = [] := by
    simp only [fixOk, Bool.and_eq_true] at hf
    exact List.isEmpty_iff.mp hf.1.1.2
  refine hA.next_out hm hpc hok (fresh_blks hA hr hrB hf hg hp H') (fun q hq ↦ ?_) (hA.fixed_bound hr hf hg)
    (fun a h ↦ ?_) ⟨σ, H'⟩
  · rw [hal] at hq
    cases hq
  · refine h.elim (fun h ↦ ?_) False.elim
    exact (hA.lim_cov C hr hrB hl hf (hlow 17 (by decide)) (hlow 5 (by decide)) h).imp_right .inr

/-- **A call**, to the cut `B` after it, or to a stop of the callee. -/
theorem AtB.call (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {Stp : MachineState → Prop}
    {Pre : RtState → MachineData → Prop} {Post : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecTo Stp (Kraken.label! l) (Pre σ) (Post σ)) {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true)
    (hck : callCk nb A B σs res resM Sy lim clim = true) (hSc : Sc + fsz ≤ S)
    (hPre : ∀ σ, Held rt S σ0 m0 (bx g) (blks nb A g) (P g) σ st1.data → RtPre rt Sc σ st1.data →
      rspOf st1.data = base m0 → Pre σ st1.data)
    (hPost : ∀ σ d2, Held rt S σ0 m0 (bx g) (blks nb A g) (P g) σ st1.data → rspOf st1.data = base m0 →
      Post σ st1.data d2 → ∃ σ2 gone came rest,
        Eff rt Sc σ σ2 (InLim (A.envAt k g st.data) clim) gone came st1.data d2 ∧ (∀ b ∈ gone, b ∈ bx g) ∧
        (bx g ++ blks nb A g).Perm (gone ++ rest) ∧
        (bx' (gC σs res resM (A.envAt k g st.data) d2) ++
          blks nb B (gC σs res resM (A.envAt k g st.data) d2)).Perm (came ++ rest) ∧
        ((∀ a, InRegions rest a → ¬ InLim (A.envAt k g st.data) clim a → d2.dmem.get? a = st1.data.dmem.get? a) →
          ∀ d' : DataMem, (∀ a, InRegions (bx' (gC σs res resM (A.envAt k g st.data) d2)) a →
            d'.get? a = d2.dmem.get? a) → P' (gC σs res resM (A.envAt k g st.data) d2) d')) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtB k nb rt S σ0 m0 B bx' P' g' st2) ∨ Stp st2) st1 := by
  simp only [callCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨hr, hrB⟩, hl⟩, hf⟩, hrsp⟩ := hck
  obtain ⟨hl1, hcl⟩ := all_append_iff.mp hl
  obtain ⟨-, hll⟩ := all_append_iff.mp hl1
  obtain ⟨σ, H0⟩ := hA.p
  have hw := hok
  simp only [callOk2, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs18, he18⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, -⟩, -⟩ := hw
  have H := hA.leaf C hr hll hw hm H0
  have hr0 := hr
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr0
  obtain ⟨⟨⟨⟨⟨-, -⟩, h0⟩, -⟩, hborn⟩, -⟩ := hr0
  have hsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := A.envAt k g st.data) (b := g 17) (n := fsz + 8)
      (by show (A.regions g)[0]? = _; rw [Cut.regions_get, h0]; rfl), hA.base0]
    exact BitVec.add_zero _
  have hrt := H.rtPre C hsp hSc
  have hal : B.aliases = [] := by
    simp only [fixOk, Bool.and_eq_true] at hf
    exact List.isEmpty_iff.mp hf.1.1.2
  refine (At2.callS hA hm hpc (hspec σ) (hPre σ H hrt hsp) rfl hok
    (P' := fun g d ↦ ∃ σ, Held rt S σ0 m0 (bx' g) (blks nb B g) (P' g) σ d) (H' := NoH)
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data Sc a ∨ (∃ σ2 gone came d2, Eff rt Sc σ σ2
      (InLim (A.envAt k g st.data) clim) gone came st1.data d2 ∧ (∀ b ∈ gone, b ∈ bx g) ∧ InRegions gone a) ∨
      (st1.data.dmem.get? a).isNone) fun st2 hq ↦ ?_).mono fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  obtain ⟨σ2, gone, came, rest, E, htk, hp1, hp2, hP⟩ := hPost σ st2.data H hsp hq
  have hWc : ∀ a, InLim (A.envAt k g st.data) clim a → Mine m0 a ∨ Src σ0 m0 a := fun a h ↦
    (hA.range hr hcl h).imp_right fun h ↦ (H.block_byte (inRegions_append.mpr (.inr h))).2.2.2
  have H' := H.call C hsp hSc E hWc hp1 hp2 hP
  have hbx : ∀ {gone : List Blk}, (∀ b ∈ gone, b ∈ bx g) → ∀ {a}, InRegions gone a → InRegions (bx g) a :=
    fun h _ ⟨b, hb, ha⟩ ↦ ⟨b, h b hb, ha⟩
  have hsrc : ∀ {a}, InRegions (bx g) a → Src σ0 m0 a := fun h ↦
    (H.block_byte (inRegions_append.mpr (.inl h))).2.2.2
  have hRc : ∀ a, (σ.own a ∨ scratch st1.data Sc a ∨ (∃ σ2 gone came d2, Eff rt Sc σ σ2
      (InLim (A.envAt k g st.data) clim) gone came st1.data d2 ∧ (∀ b ∈ gone, b ∈ bx g) ∧ InRegions gone a) ∨
      (st1.data.dmem.get? a).isNone) → Out S σ0 m0 a := by
    rintro a (h | h | ⟨-, t, -, -, -, ht, h⟩ | h)
    · exact .inl (H.own h)
    · exact .inr (C.callee_out hsp hSc h)
    · exact .inl (hsrc (hbx ht h))
    · exact .inl (H.none_now h)
  have hg : ∀ j, ((σs.lookup j).isNone && !(exOf res resM).contains j) = true →
      gC σs res resM (A.envAt k g st.data) st2.data j = g j := fun j h ↦ by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [gC_gok σs res resM (A.envAt k g st.data) st2.data j h.2]
    unfold sv
    rw [Option.isNone_iff_eq_none.mp h.1]
    rfl
  have hlow : ∀ j < 18, gC σs res resM (A.envAt k g st.data) st2.data j = g j := fun j hj ↦ by
    have hx : (exOf res resM).contains j = false := by
      cases h : (exOf res resM).contains j with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp he18 j (by simpa using h)
        simp only [decide_eq_true_eq] at this
        omega
    rw [gC_gok σs res resM (A.envAt k g st.data) st2.data j hx, fixed_sv hs18 hj]
    rfl
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ .inl (hRc a h), fun r b n hb i hi h ↦ ?_,
      KeptOff.map_rt E.frame.1 fun a h ↦ ?_, E.saved⟩,
    (fun c hc ↦ nomatch hc), fresh2_none le_rfl, fun q hq ↦ ?_, hA.fixed_bound hr hf hg, fun a h ↦ ?_, σ2, H'⟩
  · refine E.frame.2.2.2.1 a fun h ↦ ha ?_
    rcases h with h | (h | h) | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl h
    · exact .inr (.inl (.inr (.inr (.inl ⟨σ2, gone, came, st2.data, E, htk, h⟩))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · by_cases hrn : r < nb
    · exact ((hA.fixed_region hr hf hg hrn).2 b n hb).2.2 i hi (hRc _ h)
    · have hpb : InRegions (blks nb A g) (b + BitVec.ofNat 64 i) :=
        ⟨(b, n), blks_get (Nat.not_lt.mp hrn) hb, inRange_base hi⟩
      obtain ⟨h1, h2, -, h4⟩ := H.block_byte (inRegions_append.mpr (.inr hpb))
      rcases h with h | h | ⟨-, t, -, -, -, ht, h⟩ | h
      · exact h2 h
      · exact (C.stack_byte (C.callee_stack hsp hSc (scratchRet_of_scratch h))).2.1 h4
      · exact live_apart H.apart H.live (hbx ht h) hpb
      · exact not_isNone_of_isSome h1 h
  · rcases h with h | h
    · exact ⟨.inl h, H.own h⟩
    · exact ⟨.inr (.inr (.inl ⟨σ2, gone, came, st2.data, E, htk, h⟩)), hsrc (hbx htk h)⟩
  · rw [hal] at hq
    cases hq
  · refine h.elim (fun h ↦ ?_) False.elim
    exact (hA.lim_cov C hr hrB hl hf (hlow 17 (by decide)) (hlow 5 (by decide)) h).imp_right fun h ↦ .inr (.inl h)

end

#guard_axioms AtB.edge
#guard_axioms AtB.call

end ProverAsm.Bus.X64.LayoutOf.Body
