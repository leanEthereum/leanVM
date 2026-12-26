module

public import ProverX64V3Clmul.BitFold.Facts

/-!
# `BitFold::new`, x86v3clmul: facts every step uses

- `rsp_of`: RSP at a leaf whose RSP points into the frame;
- `base_clean`: the regions of `baseRs` (the frame, the result, the GOT slots) are clean;
- `RtNow.leaf`: the runtime after a leaf whose writes are in safe regions;
- `callEff_base`: a runtime call from a cut whose regions are `baseRs` is a `CallEff`;
- `bytesAt_of_same`, `tabsAt_keep`, `nibsAt_keep`: bytes a step does not write.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off UsizeAt)
open LeanVM.Parameters

public section

theorem entry_rs : entry.rs = baseRs := rfl

theorem entry_labels : entry.labels = gotLs := rfl

theorem alloc1_labels : alloc1.labels = gotLs := rfl

variable [Host] {k : Nat} {c : Call}

/-- **RSP at a leaf** pointing `o` bytes into the frame. -/
theorem rsp_of {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own)) (h0 : A.rs[0]? = some (17, 6568))
    {S : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) S d') {o : Nat}
    (hs : S.reg .rsp = some (.ptr 0 o)) : rspOf d' = c.base + BitVec.ofNat 64 o := by
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, 6568) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, h0]
    rfl
  rw [show rspOf d' = _ from hm.regs .rsp _ hs, eval_ptr hb, hA.fixed.base_eq]

/-- **The base regions are clean**, at ghosts placing them: the frame, the result, the GOT slots. -/
theorem base_clean_of (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {g : Nat → BitVec 64} (h17 : g 17 = c.base) (h5 : g 5 = c.out)
    (h18 : g 18 = gotAddr "malloc") (h19 : g 19 = gotAddr "memset") (h20 : g 20 = gotAddr "memcpy")
    {r : Nat} (hr : r < 5) {b : BitVec 64} {n : Nat} (hb : (B.regions g)[r]? = some (b, n)) :
    Clean c b n := by
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at hb
  match r, hr, hb with
  | 0, _, hb => cases hb; rw [h17]; exact he.frame_clean
  | 1, _, hb => cases hb; rw [h5]; exact he.out_clean
  | 2, _, hb => cases hb; rw [h18]; exact he.got_clean (by decide)
  | 3, _, hb => cases hb; rw [h19]; exact he.got_clean (by decide)
  | 4, _, hb => cases hb; rw [h20]; exact he.got_clean (by decide)

/-- **The base regions are clean** at a cut: the frame, the result, the GOT slots. -/
theorem base_clean (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hlab : A.labels = gotLs) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own)) {r : Nat} (hr : r < 5) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) : Clean c b n := by
  obtain ⟨h17, h5, h18, h19, h20⟩ := base_ghosts hrs hlab hA
  exact base_clean_of he hrs h17 h5 h18 h19 h20 hr hb

/-- **The runtime after a leaf** whose writes are in the ranges `lim`, each in a region whose bytes
are safe. -/
theorem RtNow.leaf {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own)) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    (hrt : RtNow c σ' bl st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true)
    (hs : ∀ q ∈ lim, ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Safe σ' (b + BitVec.ofNat 64 i)) : RtNow c σ' bl d' := by
  refine hrt.keep (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf) fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  obtain ⟨hle, hsafe⟩ := hs q hq b sz hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hsafe i hi

/-- The frame's ranges are safe. -/
theorem frame_safe (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own)) (h0 : A.rs[0]? = some (17, 6568))
    {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[0]? = some (b, n)) :
    n = frameSize + 8 ∧ ∀ i < n, Safe σ' (b + BitVec.ofNat 64 i) := by
  have hb' : (A.regions g)[0]? = some (b, n) := hb
  rw [Cut.regions_get, h0] at hb'
  cases hb'
  refine ⟨rfl, fun i hi => ?_⟩
  rw [hA.fixed.base_eq]
  exact safe_frame he hown hi

/-- **A runtime call from a cut over the base regions** is a `CallEff`. -/
theorem callEff_base (he : Entry c) {A B : Cut2} (hrs : A.rs = baseRs) (hlab : A.labels = gotLs)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own))
    {S : SState} {d1 d2 : MachineData} (hm : Match (A.envAt k g st.data) S d1)
    {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)} (hrt : RtNow c σ' bl d1)
    (hd : rspOf d1 = c.base) (hk0 : KeptOff c.σ.own c.m0.dmem d1.dmem)
    (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2) {g' : Nat → BitVec 64} {p : Nat}
    {clim : List (Nat × Nat × Nat)} :
    CallEff (A.envAt k g st.data) (Out c) c.m0 B g' p clim (rtFoot c σ' d1) d1 d2 (rtRel c.σ.own) := by
  have hr5 : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) → r < 5 := fun r b n hb =>
    by
      have := regions_lt (B := A.toCut) (g' := g) hb
      rw [hrs] at this
      simpa [baseRs] using this
  have hcl : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) → Clean c b n :=
    fun r b n hb => base_clean he (more := []) (by rw [hrs, List.append_nil]) hlab hA (hr5 r b n hb) hb
  exact callEff_rt he hrt hd hk0 hpost
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi => ⟨not_own_clean hrt.own (hcl r b n hr) hi,
      he.not_scratch_clean hd (hcl r b n hr) hi⟩

/-! ## Bytes a step keeps -/

omit [Host] in
/-- A heapish byte is in no clean region. -/
theorem heapish_not_clean {a : BitVec 64} (hh : Heapish c a) {b : BitVec 64} {n : Nat}
    (hcl : Clean c b n) {i : Nat} (hi : i < n) : a ≠ b + BitVec.ofNat 64 i := by
  rintro rfl
  rcases hh with h | h
  · exact hcl.2.2 i hi (.inl h)
  · have := hcl.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

omit [Host] in
/-- A heapish byte is in none of the ranges `lim` of clean regions. -/
theorem heapish_not_inLim {env : Env} {lim : List (Nat × Nat × Nat)}
    (hcl : ∀ q ∈ lim, ∀ b n, env.regions[q.1]? = some (b, n) → q.2.2 ≤ n ∧ Clean c b n)
    {a : BitVec 64} (hh : Heapish c a) : ¬InLim env lim a := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hle, hc⟩ := hcl q hq b sz hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact heapish_not_clean hh hc hi rfl

/-- The bytes of a block handed out from the entry are heapish. -/
theorem RtNow.heapish {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {b : BitVec 64 × Nat} (hb : b ∈ bl) :
    ∀ i < b.2, Heapish c (b.1 + BitVec.ofNat 64 i) :=
  heapish_handed (hrt.handed b hb)

omit [Host] in
theorem TabsAt.keep {T : BitVec 64} {j : Nat} {d d' : DataMem} (h : TabsAt c T j d) (hj : j ≤ c.nc)
    (hs : ∀ i < tabsLen c, d'.get? (T + BitVec.ofNat 64 i) = d.get? (T + BitVec.ofNat 64 i)) :
    TabsAt c T j d' := by
  intro j' hj' v hv i hi
  have hl : (E.toBytes (c.bf.tables j' v)).length = 24 := by
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [off, addr_add, hs _ (by simp only [tabsLen, tableBytes] at *; rw [hl] at hi; omega), ← addr_add]
  exact h j' hj' v hv i hi

omit [Host] in
theorem NibsAt.keep {N : BitVec 64} {e : Nat} {d d' : DataMem} (h : NibsAt c N e d)
    (he : e ≤ 24 * c.nc)
    (hs : ∀ i < nibsLen c, d'.get? (N + BitVec.ofNat 64 i) = d.get? (N + BitVec.ofNat 64 i)) :
    NibsAt c N e d' := by
  intro e' he' hh hhl i hi
  rw [off, hs _ (by simp only [nibsLen, entryBytes]; omega)]
  exact h e' he' hh hhl i hi

/-- The frame's region of a cut whose region 0 is the frame. -/
theorem region0 {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own)) (h0 : A.rs[0]? = some (17, 6568)) :
    (A.envAt k g st.data).regions[0]? = some (c.base, 6568) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, h0]
  simp only [Option.map_some, hA.fixed.base_eq]

/-- **RSP 16-aligned in the body**: `alignRsp` at any cut whose region 0 is the frame. -/
theorem align_ok (he : Entry c) {env : Env} {n : Nat} (h0 : env.regions[0]? = some (c.base, n)) :
    (alignRsp.1.eval env).toNat < alignRsp.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hal := he.align
  have hF := frameSize_eq
  have hS : c.n = frameSize + c.S := rfl
  show ((BinOp.apply .and .W64 ((Sym.ptr 0 8).eval env) (BitVec.ofNat 64 15))).toNat < 1
  rw [show (Sym.ptr 0 8).eval env = c.base + BitVec.ofNat 64 8 from eval_ptr h0 8]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [toNat_add_ofNat _ _ (by omega), show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The weights are as at the entry** at a cut whose dirty ranges are in the frame or in blocks
handed out. -/
theorem weights_same (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st (rtRel c.σ.own)) (hH : ∀ a, H g a → Heapish c a)
    (hd : ∀ q ∈ A.dirty, ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) → q.2.2 ≤ n ∧
      ((b = c.base ∧ n = frameSize + 8) ∨ ∀ i < n, Heapish c (b + BitVec.ofNat 64 i))) :
    ∀ i < 24 * c.len, st.data.dmem.get? (c.w + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.w + BitVec.ofNat 64 i) := by
  intro i hi
  have hwc := he.w_clean
  have hap := he.apart_frame he.woff
  refine hA.frame _ fun h => ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · obtain ⟨hle, hfr | hheap⟩ := hd q hq b sz hb
    · obtain ⟨rfl, rfl⟩ := hfr
      unfold Apart at hap
      have := toNat_add_ofNat c.w i (by have := hwc.1; unfold NoWrap at this; omega)
      omega
    · obtain ⟨t, ht, hteq⟩ := addr_of_range (b := b) (a := c.w + BitVec.ofNat 64 i) (n := sz)
        (by omega) (by omega)
      exact heapish_not_clean (hheap t ht) hwc hi hteq.symm
  · exact heapish_not_clean (hH _ h) hwc hi rfl
  · exact hwc.2.2 i hi h
  · have := hwc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

end

end ProverX64V3Clmul.BitFold
