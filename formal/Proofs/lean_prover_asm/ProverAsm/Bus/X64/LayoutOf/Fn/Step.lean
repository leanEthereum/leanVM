module

public import ProverAsm.Bus.X64.LayoutOf.Fn.State
import ProverAsm.Heavy

/-!
# A function of the prover, cut by cut

`AtO z k nb wr A bl P g st`: at the cut `A` of the function's code at `k`. Its regions below `nb` are fixed: the frame,
the
caller's ranges, the label regions; of these `wr` are written besides the frame. Its regions from `nb` on are the open
ranges (`HeldO`), parts of the live blocks `bl g`.

- `AtO.mk`: at a cut, from the state (`HeldO`), the symbolic state and the regions' facts;
- `AtO.edge`: a leaf at a cut;
- `AtO.callT`, `AtO.call`: a call, to the cut after it or to a stop;
- `AtO.learn`: more words known at a cut;
- `AtO.alloc`: a call of `malloc`;
- `AtO.ret`: a return.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff NoH blks blks_get SpecTo Spec.to mal mal_ne Al8 frame_eff
  inRegions_append inRegions_perm inRegions_nil scratchRet_of_scratch live_apart all_append_iff)
open ProverX64V3Clmul.KeccakGkr (scratch_iff inRange_num toNat_sub_of_le not_isNone_of_isSome scratchRet_iff)

set_option linter.unusedSectionVars false

@[expose] public section

/-- What the function does not own: a byte that the runtime may hand out, or of the stack below the frame. -/
def Pm.Out (z : Pm) (a : BitVec 64) : Prop := z.Src a ∨ InRange (rspOf z.m0 - BitVec.ofNat 64 z.S) (z.S - z.F) a

/-- What a callee may take back: the runtime's memory at the entry, and the blocks given up. -/
def Pm.Rl (z : Pm) (a : BitVec 64) : Prop := z.σ0.own a ∨ InRegions z.gv a

/-- The regions of `wr` are the caller's ranges `wl`. -/
def WrOk (z : Pm) (nb : Nat) (wr : List Nat) (A : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r ∈ wr, r < nb ∧ ∀ b, (A.regions g)[r]? = some b → b ∈ z.wl

/-- **At the cut `A`.** -/
abbrev AtO [Host] (z : Pm) (k nb : Nat) (wr : List Nat) (A : Cut2) (bl : (Nat → BitVec 64) → List Blk)
    (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k z.m0 z.F z.Out NoH A (fun g d ↦ WrOk z nb wr A g ∧ ∃ σ, HeldO z (bl g) (blks nb A g) (P g) σ d) g st
    (rtRel z.Rl)

/-! ## The checks -/

/-- A range of writes: in the frame, a region of `wr`, or an open range. -/
def limOk (F nb : Nat) (wr : List Nat) (A : Cut2) (q : Nat × Nat × Nat) : Bool :=
  decide (q.2.2 ≤ if q.1 = 0 then F else if q.1 ∈ wr ∨ nb ≤ q.1 then sizeAt A.toCut q.1 else 0)

/-- The first region is the frame; the regions from `nb` on are the born ones, and none of them is read-only. -/
def rsOk (F nb : Nat) (A : Cut2) : Bool :=
  decide (1 ≤ nb) && decide (nb ≤ A.rs.length) && decide (A.rs[0]? = some (17, F + 8)) &&
    (List.range A.rs.length).all (fun r ↦ A.born.contains r == decide (nb ≤ r)) && A.born.all
        (fun r ↦ decide (nb ≤ r)) &&
    A.ro.all fun r ↦ decide (r < nb)

/-- A bound that says that a place of a fixed region is aligned. -/
def fixBound (nb : Nat) : Sym → Bool
  | .bin .and .W64 (.ptr r _) (.lit _) => decide (r < nb)
  | _ => false

/-- The fixed regions of `B` are those of `A`, with the same bases; `fix j`: the edge keeps the ghost `j`. -/
def fixOk (F nb : Nat) (wr : List Nat) (A B : Cut2) (fix : Nat → Bool) : Bool :=
  decide (B.rs.take nb = A.rs.take nb) && (A.rs.take nb).all (fun q ↦ decide (0 < q.2) && fix q.1) &&
    B.bounds.all (fun q ↦ decide (q ∈ A.bounds) && fixBound nb q.1) && B.aliases.isEmpty &&
    decide ((0, 0, F) ∈ B.dirty) && wr.all fun r ↦ decide ((r, 0, sizeAt A.toCut r) ∈ B.dirty)

/-- The check of an edge. -/
def edgeCk (F nb : Nat) (wr : List Nat) (A B : Cut2) (σs : List (Nat × Sym)) (p : Nat) (lim : List (Nat × Nat × Nat)) :
    Bool :=
  decide (nb ≤ p) && rsOk F nb A && rsOk F nb B && (A.dirty ++ lim).all (limOk F nb wr A) &&
    fixOk F nb wr A B fun j ↦ (σs.lookup j).isNone

/-- The check of a call. -/
def callCk (F nb : Nat) (wr : List Nat) (A B : Cut2) (σs : List (Nat × Sym)) (res : List (Reg64 × Nat))
    (resM : List (Nat × Nat × Nat)) (Sy : SState) (lim clim : List (Nat × Nat × Nat)) : Bool :=
  rsOk F nb A && rsOk F nb B && (A.dirty ++ lim ++ clim).all (limOk F nb wr A) &&
    fixOk F nb wr A B (fun j ↦ (σs.lookup j).isNone && !(exOf res resM).contains j) &&
    decide (Sy.reg .rsp = some (.ptr 0 0)) && decide (B.rs = A.rs) &&
    A.rs.all fun q ↦ (σs.lookup q.1).isNone && !(exOf res resM).contains q.1

/-- The check of a return. -/
def retCk (F nb : Nat) (wr : List Nat) (A : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  exitOk F A.toCut Sy (.var 16) lim && rsOk F nb A && (A.dirty ++ lim).all (limOk F nb wr A)

end

public section

variable [Host] {z : Pm} {k nb p Sc : Nat} {wr : List Nat} {σ : RtState} {A B : Cut2}
  {bl bl' : (Nat → BitVec 64) → List Blk} {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {Sy : SState} {σs : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)}

/-! ## The regions -/

theorem AtO.base0 (hA : AtO z k nb wr A bl P g st) : g 17 = z.base := by
  unfold Pm.base
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

theorem AtO.reg0 (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true) :
    (A.regions g)[0]? = some (z.base, z.F + 8) := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨-, -⟩, h0⟩, -⟩, -⟩, -⟩ := hr
  rw [Cut.regions_get, h0, ← hA.base0]
  rfl

theorem nb_pos {F : Nat} (hr : rsOk F nb A = true) : 1 ≤ nb := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact hr.1.1.1.1.1

theorem mem_born {F : Nat} (hr : rsOk F nb A = true) {r : Nat} (hl : r < A.rs.length) : r ∈ A.born ↔ nb ≤ r := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  have := List.all_eq_true.mp hr.1.1.2 r (List.mem_range.mpr hl)
  rw [beq_iff_eq] at this
  rw [← decide_eq_true_iff (p := nb ≤ r), ← this, List.contains_iff_mem]

/-- **A byte that the function writes** is the frame's, the ranges' `wl` or an open range's. -/
theorem AtO.range (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true)
    (hl : lim.all (limOk z.F nb wr A) = true) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) :
    z.Mine a ∨ InRegions (blks nb A g) a := by
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [limOk, decide_eq_true_eq] at hq'
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  have hsz := sizeAt_of hb'
  have hw := hA.wf.noWrap _ _ _ hb
  have hin : q.2.2 ≤ sz → InRange b sz a := fun h ↦ (ProverX64V3Clmul.Runtime.inRange_iff hw).mpr (by omega)
  split at hq'
  · rename_i e
    rw [e, hA.reg0 hr] at hb'
    cases hb'
    refine .inl (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  · split at hq'
    · rename_i e
      by_cases h' : nb ≤ q.1
      · exact .inr ⟨(b, sz), blks_get h' hb', hin (hsz ▸ hq')⟩
      · exact .inl (.inr ⟨(b, sz), (hA.p.1 q.1 (e.resolve_right h')).2 _ hb', hin (hsz ▸ hq')⟩)
    · omega

/-- **The state after a leaf.** -/
theorem AtO.leaf (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true)
    (hl : lim.all (limOk z.F nb wr A) = true) (hw : writesWithin Sy lim = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (H : HeldO z (bl g) (blks nb A g) (P g) σ st.data) :
    HeldO z (bl g) (blks nb A g) (P g) σ st'.data :=
  H.leaf C (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) hm.df fun _ h ↦ hA.range hr hl h

/-- **A fixed region** of the next cut: the same as before, not wrapping, none of its bytes outer memory. -/
theorem AtO.fixed_region (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true) {fix : Nat → Bool}
    (hf : fixOk z.F nb wr A B fix = true) {g' : Nat → BitVec 64} (hg : ∀ j, fix j = true → g' j = g j) {r : Nat}
    (hrn : r < nb) : (B.regions g')[r]? = (A.regions g)[r]? ∧ ∀ b n, (A.regions g)[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, ¬ z.Out (b + BitVec.ofNat 64 i) := by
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
  · have := (mem_born hr (regions_lt h)).mp hb
    omega

/-- The bounds of the next cut: the alignment of fixed regions. -/
theorem AtO.fixed_bound (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true) {fix : Nat → Bool}
    (hf : fixOk z.F nb wr A B fix = true) {g' : Nat → BitVec 64} (hg : ∀ j, fix j = true → g' j = g j)
    {d : MachineData} : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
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
  · rename_i r o n e
    simp only [decide_eq_true_eq] at hfx
    rw [e] at hbd ⊢
    have he : (B.envAt k g' d).base r = (A.envAt k g st.data).base r := by
      show (((B.regions g')[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
      rw [(hA.fixed_region hr hf hg hfx).1]
    simp only [Sym.eval] at hbd ⊢
    rw [he]
    exact hbd
  · cases hfx

theorem AtO.wrOk (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true) {fix : Nat → Bool}
    (hf : fixOk z.F nb wr A B fix = true) {g' : Nat → BitVec 64} (hg : ∀ j, fix j = true → g' j = g j) :
    WrOk z nb wr B g' := fun r h ↦
  ⟨(hA.p.1 r h).1, fun b hb ↦ (hA.p.1 r h).2 b ((hA.fixed_region hr hf hg (hA.p.1 r h).1).1 ▸ hb)⟩

/-- The written ranges, in the next cut. -/
theorem AtO.lim_cov (hA : AtO z k nb wr A bl P g st) (hr : rsOk z.F nb A = true)
    (hl : lim.all (limOk z.F nb wr A) = true) {fix : Nat → Bool}
    (hf : fixOk z.F nb wr A B fix = true) {g' : Nat → BitVec 64} (hg : ∀ j, fix j = true → g' j = g j)
    {d : MachineData} {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) :
    InLim (B.envAt k g' d) B.dirty a ∨ z.Out a := by
  obtain ⟨-, σ, H⟩ := hA.p
  have hf' := hf
  simp only [fixOk, Bool.and_eq_true, decide_eq_true_eq] at hf'
  obtain ⟨⟨-, hd0⟩, hd1⟩ := hf'
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [limOk, decide_eq_true_eq] at hq'
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  have hsz := sizeAt_of hb'
  have hin : q.1 < nb → (B.regions g')[q.1]? = some (b, sz) := fun h ↦ (hA.fixed_region hr hf hg h).1.trans hb'
  split at hq'
  · rename_i e
    refine .inl ⟨_, hd0, b, sz, ?_, by simp only; omega, by simp only; omega⟩
    rw [← e]
    exact hin (by rw [e]; exact nb_pos hr)
  · split at hq'
    · rename_i e
      by_cases h' : nb ≤ q.1
      · refine .inr (.inl (H.block_byte (H.op_byte ⟨(b, sz), blks_get h' hb', ?_⟩)).2.2.2)
        exact (ProverX64V3Clmul.Runtime.inRange_iff (hA.wf.noWrap _ _ _ hb)).mpr (by omega)
      · have := List.all_eq_true.mp hd1 q.1 (e.resolve_right h')
        simp only [decide_eq_true_eq] at this
        exact .inl ⟨_, this, b, sz, hin (by omega), by simp only; omega, by simp only; omega⟩
    · omega

/-- **The open regions of a cut are parts of the state's blocks**: fresh. -/
theorem fresh_op (hrB : rsOk z.F nb B = true) (hp : nb ≤ p) {g' : Nat → BitVec 64} {d : MachineData} {b' : List Blk}
    {Q : DataMem → Prop} (hfx : ∀ r < nb, ∀ b n, (B.regions g')[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, ¬ z.Out (b + BitVec.ofNat 64 i))
    (H : HeldO z b' (blks nb B g') Q σ d) : Fresh2 z.m0 d z.Out B g' p := by
  intro r hpr b n hb
  have hmem := blks_get (nb := nb) (hp.trans hpr) hb
  obtain ⟨hpos, hnw, hin⟩ := H.opn.1 _ hmem
  have hblk : ∀ i < n, z.Src (b + BitVec.ofNat 64 i) := fun i hi ↦ (H.block_byte (hin _ (inRange_base hi))).2.2.2
  refine ⟨fun i hi ↦ (H.block_byte (hin _ (inRange_base hi))).1, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun hnb ↦ ?_,
    fun _ i hi ↦ .inl (.inl (hblk i hi))⟩
  · by_cases h2 : r2 < nb
    · obtain ⟨hn2, hw2, ho2⟩ := hfx r2 h2 _ _ hb2
      by_contra hc
      obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hc
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, e⟩ := addr_of_range h3 h4
      exact ho2 j hj (e ▸ .inl (hblk i hi))
    · have hpw := H.opn.2
      have hget : ∀ r b, nb ≤ r → (B.regions g')[r]? = some b → (blks nb B g')[r - nb]? = some b := fun r b hr h ↦ by
        rw [blks, List.getElem?_drop, show nb + (r - nb) = r by omega]
        exact h
      obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.mp (hget r _ (hp.trans hpr) hb)
      obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp (hget r2 _ (Nat.not_lt.mp h2) hb2)
      rcases Nat.lt_or_gt_of_ne (show r - nb ≠ r2 - nb by omega) with h | h
      · have := List.pairwise_iff_getElem.mp hpw _ _ hi1 hj1 h
        rwa [hi2, hj2] at this
      · have := List.pairwise_iff_getElem.mp hpw _ _ hj1 hi1 h
        rw [hi2, hj2] at this
        unfold Apart at this ⊢
        simp only at this
        omega
  · exact absurd ((mem_born hrB (regions_lt hb)).mpr (hp.trans hpr)) hnb

/-! ## The rules -/

/-- **At a cut**, from the state, the symbolic state and the fixed regions' facts. -/
theorem AtO.mk (C : z.Ok) (H : HeldO z (bl g) (blks nb B g) (P g) σ st.data) (hpc : st.pc = Host.addrOf (k + B.i))
    (hfix : Fixed z.m0 z.F g) (hm : Match (B.envAt k g st.data) B.S st.data) (hrB : rsOk z.F nb B = true)
    (hwr : WrOk z nb wr B g) (hd0 : (0, 0, z.F) ∈ B.dirty)
    (hwl : ∀ a, InRegions z.wl a → InLim (B.envAt k g st.data) B.dirty a)
    (hfx : ∀ r < nb, ∀ b n, (B.regions g)[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, ¬ z.Out (b + BitVec.ofNat 64 i))
    (hdis : ∀ r r2 b b2 n n2, r < nb → r2 < nb → r ∉ B.ro → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → Apart b n b2 n2) : AtO z k nb wr B bl P g st := by
  have hfr := fresh_op hrB (le_refl nb) hfx H
  have hro : ∀ r ∈ B.ro, r < nb := by
    simp only [rsOk, Bool.and_eq_true] at hrB
    exact fun r hr ↦ of_decide_eq_true (List.all_eq_true.mp hrB.2 r hr)
  have h0 : (B.regions g)[0]? = some (z.base, z.F + 8) := by
    simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hrB
    rw [Cut.regions_get, hrB.1.1.1.2]
    unfold Pm.base
    rw [← hfix.base, BitVec.add_sub_cancel]
    rfl
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  refine ⟨hpc, hfix, ⟨fun r b n hb ↦ ?_, fun r b n hb i hi ↦ ?_, fun r r2 b b2 n n2 hr hne hb hb2 ↦ ?_⟩, hm,
    KeptOff.rel H.frame.1, H.frame.2.2.2.1.mono fun a h ↦ ?_, fun r b n hb hnb ↦ ?_, fun r hr b n hb ↦
        ?_,
    hwr, σ, H⟩
  · by_cases h : r < nb
    · exact (hfx r h b n hb).2.1
    · exact (hfr r (Nat.not_lt.mp h) b n hb).2.1
  · by_cases h : r < nb
    · exact H.kept fun hs ↦ (hfx r h b n hb).2.2 i hi (.inl hs)
    · exact (hfr r (Nat.not_lt.mp h) b n hb).1 i hi
  · by_cases h : r < nb
    · by_cases h2 : r2 < nb
      · exact hdis r r2 b b2 n n2 h h2 hr hne hb hb2
      · have := (hfr r2 (Nat.not_lt.mp h2) b2 n2 hb2).2.2.1 r b n hne hb (.inr hr)
        unfold Apart at this
        omega
    · exact (hfr r (Nat.not_lt.mp h) b n hb).2.2.1 r2 b2 n2 hne.symm hb2 (.inl hr)
  · rcases h with h | (h | h) | h | h
    · exact .inr (.inr (.inl (.inl (.inl h))))
    · by_cases hlo : (rspOf z.m0).toNat - z.F ≤ a.toNat
      · refine .inl ⟨_, hd0, _, _, h0, ?_, ?_⟩ <;> rw [s4] <;> rw [scratch_iff s1] at h <;> simp only <;> omega
      · refine .inr (.inr (.inl (.inr ?_)))
        rw [scratch_iff s1] at h
        rw [inRange_num (toNat_sub_of_le s1) (by omega)]
        omega
    · exact .inl (hwl a h)
    · exact .inr (.inr (.inl (.inl (.inr (.inr h)))))
    · exact .inr (.inr (.inr h))
  · exact (hfx r (Nat.not_le.mp fun h ↦ hnb ((mem_born hrB (regions_lt hb)).mpr h)) b n hb).2.2
  · exact (hfr r ((mem_born hrB (regions_lt hb)).mp hr) b n hb).2.2.2.2 hr

/-- **A leaf at a cut.** -/
theorem AtO.edge (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σs A B p Sy lim = true)
    (hck : edgeCk z.F nb wr A B σs p lim = true)
    (hH : ∀ σ, HeldO z (bl g) (blks nb A g) (P g) σ st'.data →
      HeldO z (bl' (gOf σs (A.envAt k g st.data))) (blks nb B (gOf σs (A.envAt k g st.data)))
        (P' (gOf σs (A.envAt k g st.data))) σ st'.data) :
    AtO z k nb wr B bl' P' (gOf σs (A.envAt k g st.data)) st' := by
  simp only [edgeCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨hp, hr⟩, hrB⟩, hl⟩, hf⟩ := hck
  obtain ⟨hld, hll⟩ := all_append_iff.mp hl
  obtain ⟨hwr, σ, H⟩ := hA.p
  have hw := hok
  simp only [edgeOk2, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfx, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩ := hw
  have H' := hH σ (hA.leaf C hr hll hw hm H)
  have hg : ∀ j, (σs.lookup j).isNone = true → gOf σs (A.envAt k g st.data) j = g j := fun j h ↦ by
    unfold gOf sv
    rw [Option.isNone_iff_eq_none.mp h]
    rfl
  have hal : B.aliases = [] := by
    simp only [fixOk, Bool.and_eq_true] at hf
    exact List.isEmpty_iff.mp hf.1.1.2
  refine hA.next_out hm hpc hok (fresh_op hrB hp (fun r hr' b n hb ↦ ?_) H') (fun q hq ↦ ?_) (hA.fixed_bound hr hf hg)
    (fun a h ↦ ?_) ⟨hA.wrOk hr hf hg, σ, H'⟩
  · obtain ⟨e, h⟩ := hA.fixed_region hr hf hg hr'
    exact h b n (e ▸ hb)
  · rw [hal] at hq
    cases hq
  · refine h.elim (fun h ↦ ?_) False.elim
    exact (hA.lim_cov hr hl hf hg h).imp_right .inr

/-- **A call**, to the cut `B` after it, or to a stop of the callee. The blocks `gone g` go, the callee's own come, and
`rest g` stay; the open ranges are parts of these. What the callee chose, as the blocks it hands out, is `t`. -/
theorem AtO.callT {τ : Type} {bl' : τ → (Nat → BitVec 64) → List Blk} {P' : τ → (Nat → BitVec 64) → DataMem → Prop}
    (C : z.Ok) (hA : AtO z k nb wr A bl P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {Stp : MachineState → Prop}
    {Pre : RtState → MachineData → Prop} {Post : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecTo Stp (Kraken.label! l) (Pre σ) (Post σ)) {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true)
    (hck : callCk z.F nb wr A B σs res resM Sy lim clim = true) (hSc : Sc + z.F ≤ z.S) {rest : List Blk}
    (hrest : ∀ a, InRegions (blks nb A g) a → InRegions rest a)
    (hPre : ∀ σ, HeldO z (bl g) (blks nb A g) (P g) σ st1.data → RtPre z.rt Sc σ st1.data →
      rspOf st1.data = z.base → Pre σ st1.data)
    (hPost : ∀ σ d2, HeldO z (bl g) (blks nb A g) (P g) σ st1.data → rspOf st1.data = z.base →
      Post σ st1.data d2 → ∃ t σ2 gone came,
        Eff z.rt Sc σ σ2 (InLim (A.envAt k g st.data) clim) gone came st1.data d2 ∧ (bl g).Perm (gone ++ rest) ∧
        (bl' t (gC σs res resM (A.envAt k g st.data) d2)).Perm (came ++ rest) ∧
        ((∀ a, InRegions rest a → ¬ InLim (A.envAt k g st.data) clim a → d2.dmem.get? a = st1.data.dmem.get? a) →
          ∀ d' : DataMem, (∀ a, InRegions (bl' t (gC σs res resM (A.envAt k g st.data) d2)) a →
            ¬ InRegions (blks nb A g) a → d'.get? a = d2.dmem.get? a) → P' t
                (gC σs res resM (A.envAt k g st.data) d2) d')) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ t g', AtO z k nb wr B (bl' t) (P' t) g' st2) ∨ Stp st2) st1 := by
  simp only [callCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨hr, hrB⟩, hl⟩, hf⟩, hrsp⟩, hrs⟩, hgh⟩ := hck
  obtain ⟨hl1, hcl⟩ := all_append_iff.mp hl
  obtain ⟨-, hll⟩ := all_append_iff.mp hl1
  obtain ⟨hwr, σ, H0⟩ := hA.p
  have hw := hok
  simp only [callOk2, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs18, he18⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, -⟩, -⟩ := hw
  have H := hA.leaf C hr hll hw hm H0
  have hsp : rspOf st1.data = z.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := A.envAt k g st.data) (hA.reg0 hr)]
    exact BitVec.add_zero _
  have hrt := H.rtPre C hsp hSc
  have hal : B.aliases = [] := by
    simp only [fixOk, Bool.and_eq_true] at hf
    exact List.isEmpty_iff.mp hf.1.1.2
  have hg : ∀ (d2 : MachineData) j, ((σs.lookup j).isNone && !(exOf res resM).contains j) = true →
      gC σs res resM (A.envAt k g st.data) d2 j = g j := fun d2 j h ↦ by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [gC_gok σs res resM (A.envAt k g st.data) d2 j h.2]
    unfold sv
    rw [Option.isNone_iff_eq_none.mp h.1]
    rfl
  have hblk : ∀ d2 : MachineData, blks nb B (gC σs res resM (A.envAt k g st.data) d2) = blks nb A g := fun d2 ↦ by
    unfold blks
    congr 1
    show B.rs.map _ = A.rs.map _
    rw [hrs]
    exact List.map_congr_left fun q hq ↦ by rw [hg d2 q.1 (List.all_eq_true.mp hgh q hq)]
  refine (At2.callS hA hm hpc (hspec σ) (hPre σ H hrt hsp) rfl hok
    (P' := fun g d ↦ WrOk z nb wr B g ∧ ∃ t σ, HeldO z (bl' t g) (blks nb B g) (P' t g) σ d) (H' := NoH)
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data Sc a ∨ (∃ σ2 gone came d2, Eff z.rt Sc σ σ2
      (InLim (A.envAt k g st.data) clim) gone came st1.data d2 ∧ (bl g).Perm (gone ++ rest) ∧ InRegions gone a) ∨
      (st1.data.dmem.get? a).isNone) fun st2 hq ↦ ?_).mono fun st2 h ↦ h.imp_left fun h ↦ ?_
  swap
  · obtain ⟨hw, t, hH⟩ := h.p
    exact ⟨t, _, h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, hw, hH⟩
  obtain ⟨t, σ2, gone, came, E, hp1, hp2, hP⟩ := hPost σ st2.data H hsp hq
  have hWc : ∀ a, InLim (A.envAt k g st.data) clim a → z.Mine a ∨ z.Src a := fun a h ↦
    (hA.range hr hcl h).imp_right fun h ↦ (H.block_byte (H.op_byte h)).2.2.2
  have H' := H.call C hsp hSc E hWc hp1 hp2 hrest hP
  rw [← hblk st2.data] at H'
  have hbl : ∀ {gone : List Blk}, (bl g).Perm (gone ++ rest) → ∀ {a}, InRegions gone a → InRegions (bl g) a :=
    fun h _ ha ↦ (inRegions_perm h).mpr (inRegions_append.mpr (.inl ha))
  have hsrc : ∀ {a}, InRegions (bl g) a → z.Src a := fun h ↦ (H.block_byte h).2.2.2
  have hRc : ∀ a, (σ.own a ∨ scratch st1.data Sc a ∨ (∃ σ2 gone came d2, Eff z.rt Sc σ σ2
      (InLim (A.envAt k g st.data) clim) gone came st1.data d2 ∧ (bl g).Perm (gone ++ rest) ∧ InRegions gone a) ∨
      (st1.data.dmem.get? a).isNone) → z.Out a := by
    rintro a (h | h | ⟨-, t, -, -, -, ht, h⟩ | h)
    · exact .inl (H.own h)
    · exact .inr (C.callee_out hsp hSc h)
    · exact .inl (hsrc (hbl ht h))
    · exact .inl (H.none_now h)
  have hrel : ∀ {a}, z.Src a → z.Rl a ∨ Unm z.m0 a := fun h ↦ by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ .inl (hRc a h), fun r b n hb i hi h ↦ ?_,
      KeptOff.map_rt E.frame.1 fun a h ↦ ?_, E.saved⟩,
    (fun c hc ↦ nomatch hc), fresh2_none le_rfl, fun q hq ↦ ?_, hA.fixed_bound hr hf (hg st2.data), fun a h ↦ ?_,
    hA.wrOk hr hf (hg st2.data), t, σ2, H'⟩
  · refine E.frame.2.2.2.1 a fun h ↦ ha ?_
    rcases h with h | (h | h) | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl h
    · exact .inr (.inl (.inr (.inr (.inl ⟨σ2, gone, came, st2.data, E, hp1, h⟩))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · by_cases hrn : r < nb
    · exact ((hA.fixed_region hr hf (hg st2.data) hrn).2 b n hb).2.2 i hi (hRc _ h)
    · have hop : InRegions (blks nb A g) (b + BitVec.ofNat 64 i) :=
        ⟨(b, n), blks_get (Nat.not_lt.mp hrn) hb, inRange_base hi⟩
      obtain ⟨h1, h2, -, h4⟩ := H.block_byte (H.op_byte hop)
      rcases h with h | h | ⟨-, t, -, -, -, ht, h⟩ | h
      · exact h2 h
      · exact (C.stack_byte (C.callee_stack hsp hSc (scratchRet_of_scratch h))).2.1 h4
      · exact live_apart H.apart (H.live.trans (ht.append_right _)) h (hrest _ hop)
      · exact not_isNone_of_isSome h1 h
  · rcases h with h | h
    · exact ⟨.inl h, hrel (H.own h)⟩
    · exact ⟨.inr (.inr (.inl ⟨σ2, gone, came, st2.data, E, hp1, h⟩)), hrel (hsrc (hbl hp1 h))⟩
  · rw [hal] at hq
    cases hq
  · refine h.elim (fun h ↦ ?_) False.elim
    exact (hA.lim_cov hr hl hf (hg st2.data) h).imp_right fun h ↦ .inr (.inl h)

/-- **A call** whose blocks are named by the ghosts. -/
theorem AtO.call (C : z.Ok) (hA : AtO z k nb wr A bl P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {Stp : MachineState → Prop}
    {Pre : RtState → MachineData → Prop} {Post : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecTo Stp (Kraken.label! l) (Pre σ) (Post σ)) {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true)
    (hck : callCk z.F nb wr A B σs res resM Sy lim clim = true) (hSc : Sc + z.F ≤ z.S) {rest : List Blk}
    (hrest : ∀ a, InRegions (blks nb A g) a → InRegions rest a)
    (hPre : ∀ σ, HeldO z (bl g) (blks nb A g) (P g) σ st1.data → RtPre z.rt Sc σ st1.data →
      rspOf st1.data = z.base → Pre σ st1.data)
    (hPost : ∀ σ d2, HeldO z (bl g) (blks nb A g) (P g) σ st1.data → rspOf st1.data = z.base →
      Post σ st1.data d2 → ∃ σ2 gone came,
        Eff z.rt Sc σ σ2 (InLim (A.envAt k g st.data) clim) gone came st1.data d2 ∧ (bl g).Perm (gone ++ rest) ∧
        (bl' (gC σs res resM (A.envAt k g st.data) d2)).Perm (came ++ rest) ∧
        ((∀ a, InRegions rest a → ¬ InLim (A.envAt k g st.data) clim a → d2.dmem.get? a = st1.data.dmem.get? a) →
          ∀ d' : DataMem, (∀ a, InRegions (bl' (gC σs res resM (A.envAt k g st.data) d2)) a →
            ¬ InRegions (blks nb A g) a → d'.get? a = d2.dmem.get? a) → P'
                (gC σs res resM (A.envAt k g st.data) d2) d')) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k nb wr B bl' P' g' st2) ∨ Stp st2) st1 :=
  (AtO.callT (τ := Unit) (bl' := fun _ ↦ bl') (P' := fun _ ↦ P') C hA hm hpc hspec hok hck hSc hrest hPre
    fun σ d2 H hsp hq ↦ ⟨(), hPost σ d2 H hsp hq⟩).mono fun _ h ↦ h.imp_left fun ⟨_, h⟩ ↦ h

/-- **Words that the memory holds**, known at the cut. -/
theorem AtO.learn (hA : AtO z k nb wr A bl P g st) (ws : List Write) (hws : ∀ w ∈ ws, w.n = 8 ∧
    UsizeAt st.data.dmem (off ((A.envAt k g st.data).base w.r) w.off) (w.v.eval (A.envAt k g st.data)).toNat) :
    AtO z k nb wr { A with words := A.words ++ ws } bl P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with
    known := fun w hw i hi ↦ by
      rcases List.mem_append.mp hw with hw | hw
      · exact hA.m.known w hw i hi
      · obtain ⟨h1, h2⟩ := hws w hw
        rw [h1] at hi
        have := ProverAsm.Bus.X64.bytes_of_usizeAt h2 i hi
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **A return**: where it goes, and what the function did. -/
theorem AtO.ret (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data))) (hck : retCk z.F nb wr A Sy lim = true) :
    st'.pc = retOf z.m0 ∧ rspOf st'.data = rspOf z.m0 + 8#64 ∧ ∃ σ,
      Eff z.rt z.S z.σ0 σ (InRegions z.wl) z.gv (bl g) z.m0 st'.data ∧
      HeldO z (bl g) (blks nb A g) (P g) σ st'.data := by
  simp only [retCk, Bool.and_eq_true] at hck
  obtain ⟨⟨hex, hr⟩, hl⟩ := hck
  obtain ⟨-, hll⟩ := all_append_iff.mp hl
  obtain ⟨-, σ, H⟩ := hA.p
  have hw := hex
  simp only [exitOk, Bool.and_eq_true] at hw
  have H' := hA.leaf C hr hll hw.2 hm H
  obtain ⟨h1, h2, h3⟩ := hA.fixed.exit hm hpc hex
  exact ⟨h1, h2, σ, H'.eff C h3, H'⟩

/-- **A call of `malloc` for `sz` bytes**, its result the ghost `j`: the block is null or new. -/
theorem AtO.alloc (C : z.Ok) (hA : AtO z k nb wr A bl P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hmal : MallocSpec z.rt Sc) (hSc : Sc + z.F ≤ z.S) {j sz : Nat}
    (hok : callOk2 σs [(.rax, j)] [] A B B.rs.length Sy lim [] [] = true)
    (hck : callCk z.F nb wr A B σs [(.rax, j)] [] Sy lim [] = true) (hrdi : (reg st1.data .rdi).toNat = sz)
    (hsz : 8 ≤ sz) (hbl : ∀ d2, bl' (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) =
      mal (reg d2 .rax) sz ++ bl g)
    (hP : ∀ d2 d, let g' := gC σs [(.rax, j)] [] (A.envAt k g st.data) d2
      (g' j ≠ 0 → Al8 (g' j)) → P g d → P' g' d) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtO z k nb wr B bl' P' g' st2) st1 := by
  refine (AtO.call (Stp := fun _ ↦ False) C hA hm hpc (fun σ ↦ Spec.to (hmal σ)) hok hck hSc (rest := bl g)
    (fun a h ↦ by obtain ⟨-, σ, H⟩ := hA.p; exact H.op_byte h) (fun σ H hrt _ ↦ ⟨hrt, by omega, H.df⟩) (bl' := bl')
    (P' := P') fun σ d2 H hsp hq ↦ ?_).mono fun _ h ↦ h.elim id False.elim
  obtain ⟨⟨σ2, hpost, hres, hhole⟩, hdf⟩ := hq
  rw [hrdi] at hres
  have hgj : gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax := by
    unfold gC
    simp only [List.find?_cons_of_pos, beq_self_eq_true]
  have hE : ∀ came : List Blk, σ2.live.Perm (came ++ σ.live) → (∀ b ∈ came, ∀ a, InRange b.1 b.2 a →
      σ.own a ∨ (st1.data.dmem.get? a).isNone) →
      Eff z.rt Sc σ σ2 (InLim (A.envAt k g st.data) []) [] came st1.data d2 := fun came h1 h2 ↦
    ⟨frame_eff hpost, hpost.1.1, hdf, hhole, ⟨σ.live, .rfl, h1⟩, fun b hb a ha ↦ (h2 b hb a ha).imp_right .inl⟩
  have hPd : (∀ a, InRegions (bl g) a → ¬ InLim (A.envAt k g st.data) [] a → d2.dmem.get? a = st1.data.dmem.get? a) →
      (reg d2 .rax ≠ 0 → Al8 (reg d2 .rax)) →
      ∀ d' : DataMem, (∀ a, InRegions (bl' (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) a →
        ¬ InRegions (blks nb A g) a → d'.get? a = d2.dmem.get? a) →
        P' (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) d' := fun hs hal d' hd' ↦ by
    refine hP d2 d' (by rw [hgj]; exact hal) (H.box d' fun a ha hn ↦ ?_)
    refine (hd' a ?_ hn).trans (hs a ha fun ⟨_, h, _⟩ ↦ nomatch h)
    rw [hbl]
    exact inRegions_append.mpr (.inr ha)
  rcases hres with ⟨h0, hl⟩ | ⟨h0, hh, hal, hl⟩
  · refine ⟨σ2, [], [], hE [] (by rw [hl]; exact .rfl) (fun _ h ↦ nomatch h), .rfl, ?_, fun hs ↦ hPd hs fun h ↦
        absurd h0 h⟩
    rw [hbl, h0, mal, ite_eq_left rfl]
  · refine ⟨σ2, [], [(reg d2 .rax, sz)], hE _ (by rw [hl]; exact .rfl) (fun b hb a ha ↦ ?_), .rfl, ?_,
      fun hs ↦ hPd hs fun _ ↦ hal 3 (by decide) (by omega)⟩
    · rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      exact (hh.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id
    · rw [hbl, mal_ne h0]

end

#guard_axioms AtO.mk
#guard_axioms AtO.edge
#guard_axioms AtO.callT
#guard_axioms AtO.call
#guard_axioms AtO.learn
#guard_axioms AtO.ret
#guard_axioms AtO.alloc

end ProverAsm.Bus.X64.LayoutOf.Fn
