module

public import X86.Cfg.Sim2HeapCall
public import X86.Cfg.Sim3Lib

/-!
# Heap cuts: what a walk keeps, callee preconditions

`At2`'s rules over the frame and the outer ranges, for `At2H`: a walk keeps a range apart from the regions it writes
(`At2H.keep_apart`), so the registry (`At2H.live_leaf`); a call from the frame's base has its stack below the frame
(`At2H.rsp_call`, `At2H.win`), apart from a region's range (`At2H.argWin`) and from the heap ranges (`At2H.heapWin`).
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- A range apart from the regions a walk writes keeps its bytes across it. -/
theorem At2H.keep_apart (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) (hfit : fits A.toCut lim = true)
    {x : BitVec 64} {n : Nat} (hx : NoWrap x n)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) → Apart b nr x n) :
    ∀ i < n, st1.data.dmem.get? (x + BitVec.ofNat 64 i) = st.data.dmem.get? (x + BitVec.ofNat 64 i) := by
  intro i hi
  refine hm.sameOutside_within hA.wf hlim _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hf := List.all_eq_true.mp hfit q hq
  simp only [decide_eq_true_eq] at hf
  have hs := sizeAt_of (c := A.toCut) hb
  have := hap q hq b sz hb
  unfold NoWrap at hx
  unfold Apart at this
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- A walk keeps the registry, an outer range. -/
theorem At2H.live_leaf [AllocModel] (hA : At2H k m0 fsz O A P g st) (hO : ((base, size) : BitVec 64 × Nat) ∈ O)
    (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) : ∀ q, live st1.data.dmem q = live st.data.dmem q := fun q => by
  rw [live_congr fun i hi => hA.keep_apart hm hlim hfit base_nw (fun q _ b nr hb => hA.outer q.1 b nr hb _ hO) i hi]

variable [AllocModel] {c : Nat}

omit [AllocModel] in
theorem At2H.rsp_call (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    (h : frameCall A.toCut S fsz = true) : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  rw [show rspOf st1.data = _ from hm.regs .rsp _ h.2]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (env := A.envAt k g st.data) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    hA.fixed.base_eq]

/-- **A callee's stack** from a call at the frame's base: `K` bytes below its RSP and its return address. -/
theorem At2H.win (hA : At2H k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat}
    (hK : K ≤ stack + c) :
    K ≤ (rspOf st1.data).toNat ∧ Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      NoWrap (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) ∧
      Apart (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) base size ∧
      (∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 K) K a → InOuter (allocO m0 fsz c) a) := by
  have hr := hA.rsp_call hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hnw := hw.nw
  have hg := hw.g
  unfold NoWrap at hnw
  unfold Apart at hg
  have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr, toNat_below (by omega), hF]
  have hk1 := hm.kept hA.wf
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  refine ⟨by rw [hr, hF]; omega, fun i hi => ?_, by unfold NoWrap; omega, by unfold Apart; omega, fun a ha => ?_⟩
  · by_cases hiK : i < K
    · rw [addr_eq (b := winBase m0 fsz c) (j := stack + c - K + i) (by omega) (by omega)]
      exact (hw.map.of_kept (hA.kept.trans hk1)) _ (by omega)
    · rw [addr_eq (b := g 17) (j := i - K) (by omega) (by omega)]
      exact hk1 _ (hA.wf.mapped 0 _ _ hb (i - K) (by omega))
  · refine ⟨(winBase m0 fsz c, stack + c), List.mem_cons_self, ?_⟩
    have hnw' : (rspOf st1.data - BitVec.ofNat 64 K).toNat + K ≤ 2 ^ 64 := by omega
    rw [inRange_iff hnw'] at ha
    show InRange (winBase m0 fsz c) (stack + c) a
    rw [inRange_iff (by omega)]
    omega

/-- **A range of a region apart from a callee's window** (`K` bytes below its RSP) and its return address, for a call
from the frame's base: a region other than the frame, or the frame from offset 8. -/
theorem At2H.argWin (hA : At2H k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + c)
    {r : Nat} {b : BitVec 64} {n o len : Nat} (hb : (A.regions g)[r]? = some (b, n)) (hol : o + len ≤ n)
    (hl : 0 < len) (hr : r ≠ 0 ∨ 8 ≤ o) :
    Apart (b + BitVec.ofNat 64 o) len (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) := by
  have hr1 := hA.rsp_call hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr1, toNat_below (by omega), hF]
  have hnw := hA.wf.noWrap r b n hb
  have hbo : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold Apart
  rw [hx, hbo]
  by_cases hr0 : r = 0
  · subst hr0
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have ho : 8 ≤ o := hr.resolve_left (fun h => h rfl)
    omega
  · have hout : Apart b n (winBase m0 fsz c) (stack + c) := hA.outer r b n hb _ (win_memO m0 fsz c)
    have hdis := hA.wf.disjoint r 0 b (g 17) n (fsz + 8) hr0 hb hb0
    unfold Apart at hout
    rw [hW] at hout
    omega

/-- **A heap range apart from a callee's window** and its return address, for a call from the frame's base, the frame
no element region. -/
theorem At2H.heapWin (hA : At2H k m0 fsz (allocO m0 fsz c) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + c)
    (h0 : isH A 0 = false) {x : BitVec 64 × Nat} (hx : x ∈ A.H k g st.data) (hx0 : 0 < x.2) :
    Apart x.1 x.2 (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) := by
  have hr1 := hA.rsp_call hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hx' : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr1, toNat_below (by omega), hF]
  have h1 := hA.hO x hx hx0 _ (win_memO m0 fsz c)
  have h2 := hA.hout 0 _ _ hb0 h0 x hx
  unfold SepH at h2
  unfold Apart at h1 h2 ⊢
  rw [hW] at h1
  rw [hx']
  omega

end

end

end X86.Cfg
