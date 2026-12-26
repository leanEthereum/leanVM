module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Facts

/-!
# `quicksort`: from cut to cut

Every region of a cut after the entry is the frame (region 0), a read-only region of the function's
own bytes, or a born region in `v` or the scratch (`RegionOk`), the born ones pairwise apart
(`BornApart`). Each cut's facts (`Pq`) carry that with the direction flag and the runtime's
invariant, so that a leaf at the next cut needs only the next cut's regions and its own facts
(`next_at`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- A region of a cut: the frame; a read-only region of the function's own bytes; a born region in
`v` or the scratch. -/
def RegionOk (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2) (r : Nat) (b : BitVec 64)
    (n : Nat) : Prop :=
  (r = 0 ∧ r ∉ B.ro ∧ r ∉ B.born ∧ b = rspOf m0 - BitVec.ofNat 64 128 ∧ n = 136) ∨
    (r ∈ B.ro ∧ r ∉ B.born ∧ 0 < n ∧ NoWrap b n ∧ ∀ i < n, Mine σ S m0 (b + BitVec.ofNat 64 i)) ∨
    (r ∉ B.ro ∧ r ∈ B.born ∧ 0 < n ∧ NoWrap b n ∧ ∀ i < n, VS m0 (b + BitVec.ofNat 64 i))

/-- Every region of the cut is `RegionOk`. -/
def RegsOk (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r b n, (B.regions g)[r]? = some (b, n) → RegionOk σ S m0 B r b n

/-- The cut's born regions are pairwise apart. -/
def BornApart (B : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r r2 b b2 n n2, r ≠ r2 → r ∈ B.born → r2 ∈ B.born → (B.regions g)[r]? = some (b, n) →
    (B.regions g)[r2]? = some (b2, n2) → Apart b n b2 n2

/-- A cut's facts: the direction flag clear, the runtime's invariant, the regions, the cut's own
facts `Q`. -/
def Pq [Kraken.Labels] (rt : Runtime) (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ RegsOk σ S m0 B g ∧ BornApart B g ∧ Q g d

theorem RegsOk.bornVS {σ : RtState} {S : Nat} {m0 : MachineData} {B : Cut2} {g : Nat → BitVec 64}
    (h : RegsOk σ S m0 B g) : BornVS m0 B g := fun r hr b n hb i hi => by
  rcases h r b n hb with ⟨-, -, hnb, -⟩ | ⟨-, hnb, -⟩ | ⟨-, -, -, -, hv⟩
  · exact absurd hr hnb
  · exact absurd hr hnb
  · exact hv i hi

/-- A byte of the frame's 136 bytes, of the function's own, or of `v` or the scratch. -/
def Cls (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬Out σ S m0 a) ∨ Mine σ S m0 a ∨ VS m0 a

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat} {e c sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

/-- A byte of `v` or the scratch is data memory at the entry. -/
theorem VS.mapped (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a : BitVec 64} (h : VS m0 a) :
    (m0.dmem.get? a).isSome := by
  obtain ⟨-, hv, hn, -, -, hms, -⟩ := pre_parts hpre
  rcases h with h | h
  · have hnw := (v_region hpre).1.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact StackOffsets.usizes_mapped hv i (by rw [← hn]; exact hi)
  · have hnw := (s_region hpre).1.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact hms i hi

/-- A classified byte is data memory at the entry. -/
theorem Cls.mapped (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a : BitVec 64}
    (h : Cls σ S m0 a) : (m0.dmem.get? a).isSome := by
  rcases h with h | h | h
  · exact h.2.1
  · exact h.1
  · exact VS.mapped hpre h

/-- A region's bytes, by its class; the region does not wrap. -/
theorem RegionOk.cls (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    {r : Nat} {b : BitVec 64} {n : Nat} (h : RegionOk σ S m0 B r b n) :
    0 < n ∧ NoWrap b n ∧ ∀ i < n,
      (r = 0 ∧ scratchRet m0 S (b + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
        ¬Out σ S m0 (b + BitVec.ofNat 64 i)) ∨
      (r ∈ B.ro ∧ r ∉ B.born ∧ Mine σ S m0 (b + BitVec.ofNat 64 i)) ∨
      (r ∉ B.ro ∧ r ∈ B.born ∧ VS m0 (b + BitVec.ofNat 64 i)) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases h with ⟨rfl, -, -, rfl, rfl⟩ | ⟨h1, h2, hn, hnw, hm⟩ | ⟨h1, h2, hn, hnw, hv⟩
  · have hb : (rspOf m0 - BitVec.ofNat 64 128).toNat = (rspOf m0).toNat - 128 :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    refine ⟨by decide, by unfold NoWrap; rw [hb]; omega, fun i hi => .inl ⟨rfl, ?_⟩⟩
    have ht : (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 128 + i :=
      by rw [toNat_add_ofNat _ _ (by omega), hb]
    obtain ⟨h3, h4, -⟩ := frame_ok hpre hS (by rw [ht]; omega) (by rw [ht]; omega)
    exact ⟨h3, h4, frame_not_out hpre hS (by rw [ht]; omega) (by rw [ht]; omega)⟩
  · exact ⟨hn, hnw, fun i hi => .inr (.inl ⟨h1, h2, hm i hi⟩)⟩
  · exact ⟨hn, hnw, fun i hi => .inr (.inr ⟨h1, h2, hv i hi⟩)⟩

/-- **A cut's new regions**, from `p` on: its regions are `RegionOk`, the born ones apart. -/
theorem fresh_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {d : MachineData} (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hreg : RegsOk σ S m0 B g') (hba : BornApart B g') : Fresh2 m0 d (Out σ S m0) B g' p := by
  intro r _ b n hb
  obtain ⟨hn, hnw, hc⟩ := (hreg r b n hb).cls hpre hS
  refine ⟨fun i hi => ?_, hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun hnb i hi => ?_,
    fun hbr i hi => ?_⟩
  · rcases hc i hi with h | h | h
    · exact hk.getRt (fun ho => h.2.2.2 (.inl ho)) h.2.2.1
    · exact hk.getRt h.2.2.2.1 h.2.2.1
    · exact hk.getRt (VS.ok hpre h.2.2).1 (VS.mapped hpre h.2.2)
  · obtain ⟨hn2, hnw2, hc2⟩ := (hreg r2 b2 n2 hb2).cls hpre hS
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    have hv := hc i hi
    have hv2 := hc2 j hj
    rw [← hj'] at hv2
    rcases hv with ⟨rfl, hs, -⟩ | ⟨hr, hnb, hm⟩ | ⟨hr, hb', hv⟩ <;>
      rcases hv2 with ⟨rfl, hs2, -⟩ | ⟨hr2, hnb2, hm2⟩ | ⟨hr2, hb2', hv2⟩
    · exact hne rfl
    · exact hm2.2.2.1 hs
    · exact (VS.ok hpre hv2).2.1 hs
    · exact hm.2.2.1 hs2
    · exact hro.elim (· hr) (· hr2)
    · exact hm.2.2.2 hv2
    · exact (VS.ok hpre hv).2.1 hs2
    · exact hm2.2.2.2 hv
    · exact hap (hba r r2 b b2 n n2 (Ne.symm hne) hb' hb2' hb hb2)
  · rcases hc i hi with h | h | h
    · exact h.2.2.2
    · exact Mine.not_out hpre h.2.2
    · exact absurd h.2.1 hnb
  · rcases hreg r b n hb with ⟨-, -, hnb, -⟩ | ⟨-, hnb, -⟩ | ⟨-, -, -, -, hv⟩
    · exact absurd hbr hnb
    · exact absurd hbr hnb
    · exact .inl (.inr (.inr (hv i hi)))

/-- A byte of the frame below the return address is in a frame cut's dirty range. -/
theorem frameByte_dirty (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty) {g' : Nat → BitVec 64} {d : MachineData}
    (e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128) {a : BitVec 64} (ha : FrameByte m0 a) :
    InLim (B.envAt k g' d) B.dirty a := by
  obtain ⟨hS0, -⟩ := stack_facts hpre
  have hb : (rspOf m0 - BitVec.ofNat 64 128).toNat = (rspOf m0).toNat - 128 :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  refine ⟨(0, 0, 128), hdB, g' 17, 136, ?_, ?_, ?_⟩
  · show (B.regions g')[0]? = _
    rw [Cut.regions_get, hcB.1]; rfl
  · rw [e17, hb]; simp only; have := ha.1; omega
  · rw [e17, hb]; simp only; have := ha.2; omega

omit [Host] in
theorem ww_of_edgeOkF {k0 : Nat} {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ' A B p Sy lim = true) :
    writesWithin Sy lim = true ∧ σ'.all (fun q => decide (18 ≤ q.1)) = true := by
  have h2 := edgeOk2_of_edgeOkF h
  simp only [edgeOk2, Bool.and_eq_true] at h2
  exact ⟨h2.1.1.2, h2.1.1.1.1.1.1.1.1⟩

/-- **A leaf at the next cut**, given the next cut's regions, its aliases and its own facts. -/
theorem next_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (hreg : RegsOk σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨hdf, hinv, hregA, -, -⟩ := hA.p
  obtain ⟨hww, hfx⟩ := ww_of_edgeOkF hok
  set g' := gOf σ' (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]
    rfl
  have hframe : ∀ a, FrameByte m0 a → InLim (B.envAt k g' st'.data) B.dirty a :=
    fun a ha => frameByte_dirty hpre hS hcB hdB e17 ha
  refine hA.nextF hm hpc hok (fresh_of hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) hreg hba) hal hbd
    (fun a h => ?_) ⟨(Coarsen.df_leaf hm).trans hdf,
      inv_leaf hpre hS hA hcA hregA.bornVS hm hww hinv, hreg, hba, hQ⟩
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · obtain ⟨q, hq, rest⟩ := h
      obtain rfl := hcA.2 q hq
      exact .inl (hframe a (dirty_frame hA hcA ⟨_, List.mem_singleton_self _, rest⟩))
    · rcases writable_cases hA hcA hregA.bornVS h with h | h
      · exact .inl (hframe a h)
      · exact .inr h
  · exact .inr h

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
