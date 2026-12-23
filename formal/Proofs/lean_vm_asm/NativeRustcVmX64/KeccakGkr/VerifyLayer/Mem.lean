module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Defs
public import NativeRustcVmX64.Sumcheck.Ctx
public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.Got

/-! Memory facts for the native layer: frame locals, the two possible weight inputs, and
the read-only data shared with its callees. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck (Ctx At)
open NativeRustcVm.Transcript (tstateBytes TStateAt off)
open NativeRustcVm.KeccakGkr (claimBytes scratchBytes weightsOff weightsBytes eqOff)

@[expose] public section

/-- The frame's bytes `[o, o + n)` are the same in `d` and `d'`. -/
def FrSame (m0 : MachineData) (d d' : DataMem) (o n : Nat) : Prop :=
  ∀ i < n, d'.get? (off (stackBelow m0 frameBytes) (o + i)) =
    d.get? (off (stackBelow m0 frameBytes) (o + i))

/-- A block's writes miss the frame's bytes `[o, o + n)`. -/
def missB (o n : Nat) (S : SState) : Bool :=
  S.mem.all fun w ↦ w.r != 0 || decide (w.off + w.n ≤ o) || decide (o + n ≤ w.off)

end

public section

variable {m0 : MachineData}

theorem FrSame.refl (d : DataMem) (o n : Nat) : FrSame m0 d d o n := fun _ _ ↦ rfl

theorem FrSame.trans {d d' d'' : DataMem} {o n : Nat} (h : FrSame m0 d d' o n)
    (h' : FrSame m0 d' d'' o n) : FrSame m0 d d'' o n := fun i hi ↦ (h' i hi).trans (h i hi)

theorem FrSame.sub {d d' : DataMem} {o n o' n' : Nat} (h : FrSame m0 d d' o n) (h1 : o ≤ o')
    (h2 : o' + n' ≤ o + n) : FrSame m0 d d' o' n' := fun i hi ↦ by
  have := h (o' - o + i) (by omega)
  rwa [show o + (o' - o + i) = o' + i by omega] at this

/-- **Bytes in a kept range** are kept. -/
theorem FrSame.bytes {d d' : DataMem} {o n : Nat} (h : FrSame m0 d d' o n) {bs : List UInt8}
    (hb : NativeRustcVm.BytesAt d (off (stackBelow m0 frameBytes) o) bs) (hl : bs.length ≤ n) :
    NativeRustcVm.BytesAt d' (off (stackBelow m0 frameBytes) o) bs := fun i hi ↦ by
  rw [NativeRustcVm.Transcript.off_add, h i (by omega), ← NativeRustcVm.Transcript.off_add]
  exact hb i hi

theorem FrSame.word {d d' : DataMem} {o n : Nat} (h : FrSame m0 d d' o n) {w : UInt64}
    (hb : NativeRustcVm.WordAt d (off (stackBelow m0 frameBytes) o) w) (hl : 8 ≤ n) :
    NativeRustcVm.WordAt d' (off (stackBelow m0 frameBytes) o) w :=
  h.bytes hb (by rw [NativeRustcVm.length_wordBytes]; exact hl)

theorem FrSame.ews {d d' : DataMem} {o n : Nat} (h : FrSame m0 d d' o n) {xs : List EW}
    (hb : NativeRustcVm.EWsAt d (off (stackBelow m0 frameBytes) o) xs) (hl : 24 * xs.length ≤ n) :
    NativeRustcVm.EWsAt d' (off (stackBelow m0 frameBytes) o) xs :=
  h.bytes hb (by rw [NativeRustcVm.length_ewsBytes]; exact hl)

/-- The first check spills the pointers used by the rest of the layer. -/
structure BackArgs (m : MachineData) (d : DataMem) : Prop where
  oldWeights : NativeRustcVm.WordAt d (off (stackBelow m frameBytes) 48)
    (UInt64.ofBitVec (VerifyLayer.oldWeights m))
  tape : NativeRustcVm.WordAt d (off (stackBelow m frameBytes) 104) (UInt64.ofBitVec (tA m))
  scratch : NativeRustcVm.WordAt d (off (stackBelow m frameBytes) 112) (UInt64.ofBitVec (sA m))
  claim : NativeRustcVm.WordAt d (off (stackBelow m frameBytes) 128) (UInt64.ofBitVec (cA m))
  weights : NativeRustcVm.WordAt d (off (stackBelow m frameBytes) 192) (UInt64.ofBitVec (lA m))
  point : NativeRustcVm.WordAt d (off (stackBelow m frameBytes) 200)
    (UInt64.ofBitVec (off (cA m) 416))
  mu : NativeRustcVm.WordAt d (off (stackBelow m frameBytes) 208)
    (UInt64.ofBitVec (off (cA m) 24))

theorem BackArgs.keep {d d' : DataMem} (h : BackArgs m0 d) {o n : Nat}
    (hk : FrSame m0 d d' o n) (ho : o ≤ 48) (hn : 216 ≤ o + n) : BackArgs m0 d' := by
  have hw {j : Nat} (hj : 48 ≤ j) (hl : j + 8 ≤ 216) {w : UInt64} :
      NativeRustcVm.WordAt d (off (stackBelow m0 frameBytes) j) w →
        NativeRustcVm.WordAt d' (off (stackBelow m0 frameBytes) j) w :=
    fun ht ↦ (hk.sub (n' := 8) (by omega) (by omega)).word ht (by native_decide)
  exact ⟨hw (by native_decide) (by native_decide) h.oldWeights, hw (by native_decide) (by native_decide) h.tape,
    hw (by native_decide) (by native_decide) h.scratch, hw (by native_decide) (by native_decide) h.claim,
    hw (by native_decide) (by native_decide) h.weights, hw (by native_decide) (by native_decide) h.point,
    hw (by native_decide) (by native_decide) h.mu⟩

end

public section

variable {m0 : MachineData}

/-- The frame of a body is mapped and does not wrap. -/
theorem frame_ok (hS : StackOk m0 verifyLayerStack) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) :
    NativeRustcVm.Mapped d.dmem (stackBelow m0 frameBytes) (frameBytes + 8) ∧
      NativeRustcVm.NoWrap (stackBelow m0 frameBytes) (frameBytes + 8) :=
  ⟨NativeRustcVm.Transcript.Mapped.keeps (frame_mapped hS (by native_decide)) hk, frame_noWrap hS (by native_decide)⟩

/-- A body's block environment with the frame alone. -/
theorem wf0 (hS : StackOk m0 verifyLayerStack) {W : BitVec 64 → Prop} {o : Nat} {d : MachineData}
    (hb : Body m0 W o d) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (envB m0 d [] vars ret).WF :=
  frame_wf (frame_ok hS hb.fr.kept) (fun _ h ↦ by cases h) (List.pairwise_singleton _ _)

/-- A body's block environment with one region beside the frame. -/
theorem wf1 (hS : StackOk m0 verifyLayerStack) {W : BitVec 64 → Prop} {o : Nat} {d : MachineData}
    (hb : Body m0 W o d) {x : BitVec 64 × Nat} (hm : NativeRustcVm.Mapped d.dmem x.1 x.2)
    (hnw : NativeRustcVm.NoWrap x.1 x.2)
    (hap : NativeRustcVm.Apart (stackBelow m0 frameBytes) (frameBytes + 8) x.1 x.2)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (envB m0 d [x] vars ret).WF :=
  frame_wf (frame_ok hS hb.fr.kept) (fun y hy ↦ by
      simp only [List.mem_singleton] at hy; subst hy; exact ⟨hm, hnw⟩)
    (List.pairwise_pair.mpr hap)

/-- **A block keeps the frame's bytes** its writes miss. -/
theorem frSame_blk [Labels] {d d' : MachineData} {ex : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hwf : (envB m0 d ex vars ret).WF)
    (hm : Match (envB m0 d ex vars ret) S d') (hin : writesIn S = true) {o n : Nat}
    (hon : o + n ≤ 3928) (hmiss : missB o n S = true) : FrSame m0 d.dmem d'.dmem o n := by
  intro i hi
  rw [hm.get?_mem0 hwf fun hW ↦ ?_]
  · rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hW
  have hnw0 := hwf.noWrap 0 (stackBelow m0 frameBytes) 3928 rfl
  have hq : (off (stackBelow m0 frameBytes) (o + i)).toNat =
      (stackBelow m0 frameBytes).toNat + (o + i) :=
    NativeRustcVm.Transcript.toNat_off (by omega)
  rw [hq] at h1 h2
  have hmw := List.all_eq_true.mp hmiss w hw
  by_cases hr : w.r = 0
  · rw [hr] at hb
    cases hb
    simp only [hr, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hmw
    omega
  · have hw' := List.all_eq_true.mp hin w hw
    obtain ⟨sz', hS'⟩ : ∃ sz', S.regions[w.r]? = some sz' := by
      revert hw'
      cases S.regions[w.r]? with
      | none => simp
      | some x => exact fun _ ↦ ⟨x, rfl⟩
    rw [hS'] at hw'
    simp only [decide_eq_true_eq] at hw'
    obtain ⟨b', hb'⟩ := hm.regions _ _ hS'
    rw [hb] at hb'
    cases hb'
    have := hwf.disjoint 0 w.r (stackBelow m0 frameBytes) b 3928 sz (Ne.symm hr) rfl hb
    omega

/-- **A callee keeps the frame's bytes** above its return address it does not write. -/
theorem frSame_call (g : Geo m0) {W : BitVec 64 → Prop} {oc : Nat} {mc : MachineData}
    {d' : DataMem} (hb : Body m0 W oc mc) {Sk : Nat} (hSk : 3920 - oc + Sk ≤ 5240)
    {Wc : BitVec 64 → Prop}
    (hso : SameOutside mc.dmem d' (fun q ↦ InRange (stackBelow mc Sk) Sk q ∨ Wc q))
    {o n : Nat} (hoc : oc + 8 ≤ o) (hon : o + n ≤ 3928)
    (hWc : ∀ q, Wc q → ¬InRange (off (stackBelow m0 frameBytes) o) n q) : FrSame m0 mc.dmem d' o n := by
  intro i hi
  have hN := g.hN; have htop := g.top
  have hfo := g.fa (o := o) (by omega)
  have hnw : n ≤ 2 ^ 64 := by omega
  refine hso _ fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ hWc _ h ?_
  · have hmsp : (rspOf mc).toNat = (rspOf m0).toNat - 3920 + oc := by
      rw [hb.fr.sp]; exact g.fa (by omega)
    have hcs : (stackBelow mc Sk).toNat = (rspOf m0).toNat - 3920 + oc - Sk := by
      rw [stackBelow_toNat (by omega), hmsp]
    have hq : (off (stackBelow m0 frameBytes) (o + i)).toNat = (rspOf m0).toNat - 3920 + (o + i) :=
      g.fa (by omega)
    rw [Sym.inRange_iff (by omega), hcs, hq] at h
    omega
  · rw [← NativeRustcVm.Transcript.off_add]
    exact NativeRustcVm.Transcript.inRange_off_self hi hnw

end

/-! ## The precondition everywhere -/

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

abbrev pre_stack (h : VerifyLayerPre a s c m0) : StackOk m0 verifyLayerStack := h.1
abbrev pre_rc (h : VerifyLayerPre a s c m0) : RcAt m0 verifyLayerStack := h.2.1
abbrev pre_proj (h : VerifyLayerPre a s c m0) : ProjectAt m0 := h.2.2.1
abbrev pre_rho (h : VerifyLayerPre a s c m0) : RhoAt m0 := h.2.2.2.1
abbrev pre_embed (h : VerifyLayerPre a s c m0) : EmbedAt m0 := h.2.2.2.2.1
abbrev pre_yInv (h : VerifyLayerPre a s c m0) : YInvAt m0 := h.2.2.2.2.2.1
abbrev pre_ts (h : VerifyLayerPre a s c m0) : TStateAt m0.dmem (tA m0) a s :=
  h.2.2.2.2.2.2.1
abbrev pre_claim (h : VerifyLayerPre a s c m0) : NativeRustcVm.KeccakGkr.ClaimAt m0.dmem (cA m0) c :=
  h.2.2.2.2.2.2.2.1
abbrev pre_w (h : VerifyLayerPre a s c m0) :
    NativeRustcVm.KeccakGkr.WeightsAt m0.dmem (oldWeights m0) c := h.2.2.2.2.2.2.2.2.1
abbrev pre_step (h : VerifyLayerPre a s c m0) : (reg m0 .rdx).toNat < 12 :=
  h.2.2.2.2.2.2.2.2.2.1
abbrev pre_seg (h : VerifyLayerPre a s c m0) : SegmentsFit (reg m0 .rsi).toNat c :=
  h.2.2.2.2.2.2.2.2.2.2.1

abbrev readRegions (a : NativeRustcVm.Region) : List NativeRustcVm.Region :=
  [a, rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion]

abbrev pre_areas (h : VerifyLayerPre a s c m0) :
    Areas m0 verifyLayerStack [⟨tA m0, tstateBytes⟩, ⟨cA m0, claimBytes⟩, ⟨sA m0, scratchBytes⟩]
      (readRegions a) := h.2.2.2.2.2.2.2.2.2.2.2.1

abbrev gotAreas (m0 : MachineData) (a : NativeRustcVm.Region) : List (BitVec 64 × Nat) :=
  [(tA m0, tstateBytes), (cA m0, claimBytes), (sA m0, scratchBytes),
    (a.addr, a.size), (rcAddr, 192), (projectAddr, 128), (rhoAddr, 100),
    (embedRegion.addr, embedRegion.size), (yInvRegion.addr, yInvRegion.size)]

abbrev pre_got (h : VerifyLayerPre a s c m0) :
    GotAt m0 verifyLayerStack (gotAreas m0 a) ["memcpy", "memset"] :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Every body write misses the ordinary-memory loader slot. -/
theorem Body.got_bytes (hpre : VerifyLayerPre a s c m0)
    {W : BitVec 64 → Prop} {o : Nat} {d : MachineData}
    (hb : Body m0 W o d) (hW : ∀ q, W q → outs m0 q) :
    ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi
  have hg := (pre_got hpre).1 l hl
  have g := geo_of hpre
  have hst := noWrap_stackBelow (pre_stack hpre)
  have hgs := hg.2.2.1
  apply hb.same
  rintro (h | h)
  · exact hgs.not_inRange hg.2.1 hst hi (inRange_mono h (by omega))
  rcases hW _ h with ht | hc | hs
  · exact (hg.2.2.2 (tA m0, tstateBytes) (by simp)).not_inRange hg.2.1 g.ht hi ht
  · exact (hg.2.2.2 (cA m0, claimBytes) (by simp)).not_inRange hg.2.1 g.hc hi hc
  · have hsc : InRange (sA m0) scratchBytes (gotAddr l + BitVec.ofNat 64 i) :=
      inRange_of_off g.hs (show 38400 + 124416 ≤ 167400 by native_decide) hs
    exact (hg.2.2.2 (sA m0, scratchBytes) (by simp)).not_inRange hg.2.1 g.hs hi hsc

/-- A callee's protected subregions inherit the body's preserved loader slot. -/
theorem Body.got (hpre : VerifyLayerPre a s c m0)
    {W : BitVec 64 → Prop} {o n : Nat} {d : MachineData}
    (hb : Body m0 W o d) (hW : ∀ q, W q → outs m0 q)
    (ho : o ≤ 3920) (hn : 3920 - o + n ≤ 5240)
    {areas : List (BitVec 64 × Nat)}
    (hcover : ∀ p ∈ areas,
      ∃ b ∈ (stackBelow m0 verifyLayerStack, verifyLayerStack + 8) :: gotAreas m0 a,
        b.1.toNat ≤ p.1.toNat ∧ p.1.toNat + p.2 ≤ b.1.toNat + b.2) :
    GotAt d n areas ["memcpy", "memset"] := by
  have g := geo_of hpre
  have hN := g.hN
  have ht := g.top
  have hrsp : (rspOf d).toNat = (rspOf m0).toNat - 3920 + o := by
    rw [hb.fr.sp]
    exact g.fa (by omega)
  have hbase : (stackBelow d n).toNat = (rspOf m0).toNat - 3920 + o - n := by
    rw [stackBelow_toNat (by omega), hrsp]
  apply NativeRustcVmX64.GotAt.callee (pre_got hpre) (hb.got_bytes hpre hW) _ _ hcover
  · rw [g.sbN, hbase]; omega
  · rw [g.sbN, hbase, stack_eq]; omega

/-- A written region and a read one of the precondition apart, as numbers. -/
theorem pre_apart (h : VerifyLayerPre a s c m0) {w r : NativeRustcVm.Region}
    (hw : w ∈ stackRegion m0 verifyLayerStack ::
      [⟨tA m0, tstateBytes⟩, ⟨cA m0, claimBytes⟩, ⟨sA m0, scratchBytes⟩])
    (hr : r ∈ readRegions a) :
    w.addr.toNat + w.size ≤ r.addr.toNat ∨ r.addr.toNat + r.size ≤ w.addr.toNat :=
  areas_rs (pre_areas h) hw hr

theorem pre_rok (h : VerifyLayerPre a s c m0) {r : NativeRustcVm.Region}
    (hr : r ∈ readRegions a) :
    NativeRustcVm.Region.Ok m0.dmem r :=
  areas_ok (pre_areas h) (.inr hr)

/-- **A read-only region** is apart from every change. -/
theorem chg_not_ro (h : VerifyLayerPre a s c m0) {r : NativeRustcVm.Region}
    (hr : r ∈ readRegions a) {q : BitVec 64}
    (hq : Chg m0 (outs m0) q) : ¬InRange r.addr r.size q := by
  have g := geo_of h
  have hnw := (pre_rok h hr).2
  unfold NativeRustcVm.NoWrap at hnw
  have h0 := pre_apart h (w := stackRegion m0 verifyLayerStack) (by simp) hr
  have h1 := pre_apart h (w := ⟨tA m0, tstateBytes⟩) (by simp) hr
  have h2 := pre_apart h (w := ⟨cA m0, claimBytes⟩) (by simp) hr
  have h3 := pre_apart h (w := ⟨sA m0, scratchBytes⟩) (by simp) hr
  simp only [stackRegion, stack_eq, tstateBytes, claimBytes, scratchBytes] at h0 h1 h2 h3
  have hsb := g.sbN; have := g.hN; have := g.top; have := g.hs; have hl := g.lN
  rw [Sym.inRange_iff hnw]
  rcases hq with hq | hq | hq | hq
  · rw [Sym.inRange_iff (by rw [hsb, stack_eq]; omega), hsb, stack_eq] at hq
    rw [show stackBelow m0 5240 = stackBelow m0 verifyLayerStack by rw [stack_eq], hsb] at h0
    omega
  · change InRange (tA m0) 728 q at hq
    rw [Sym.inRange_iff g.ht] at hq; omega
  · change InRange (cA m0) 1144 q at hq
    rw [Sym.inRange_iff g.hc] at hq; omega
  · change InRange (lA m0) 124416 q at hq
    rw [Sym.inRange_iff (by omega), hl] at hq; omega

/-- **Bytes the precondition places in a read-only region** are kept. -/
theorem Body.keep_ro (h : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hWo : ∀ q, W q → outs m0 q) {o : Nat} {d : MachineData} (hb : Body m0 W o d)
    {r : NativeRustcVm.Region} (hr : r ∈ readRegions a)
    {bs : List UInt8} (hbs : NativeRustcVm.BytesAt m0.dmem r.addr bs) (hl : bs.length ≤ r.size) :
    NativeRustcVm.BytesAt d.dmem r.addr bs := fun i hi ↦ by
  rw [hb.same _ fun hq ↦ chg_not_ro h hr (hq.elim .inl fun hq ↦ .inr (hWo _ hq))
    (NativeRustcVm.Transcript.inRange_off_self (by omega) (by have := (pre_rok h hr).2; unfold NativeRustcVm.NoWrap at this; omega))]
  exact hbs i hi

/-- The multiplier's read-only second operand is the exact cubic `Y_INV`. -/
theorem Body.yInv (h : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hWo : ∀ q, W q → outs m0 q) {o : Nat} {d : MachineData} (hb : Body m0 W o d) :
    NativeRustcVm.EWAt d.dmem (Labels.label yInvL).toBitVec ⟨1, 0, 1⟩ :=
  hb.keep_ro h hWo (r := yInvRegion) (by simp) (pre_yInv h) (by change _ ≤ 24; native_decide)

/-- The RMFE instance-weight call inherits the full embed table. -/
theorem Body.embed (h : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hWo : ∀ q, W q → outs m0 q) {o : Nat} {d : MachineData} (hb : Body m0 W o d) :
    EmbedAt d :=
  hb.keep_ro h hWo (r := embedRegion) (by simp) (pre_embed h) (by
    change (rmfeEmbedW.toList.flatMap NativeRustcVm.wordBytes).length ≤ 128
    rw [NativeRustcVm.length_wordsBytes, Array.length_toList]
    native_decide)

/-- The transcript's context for calls from the frame `F`. -/
theorem ctx (h : VerifyLayerPre a s c m0) {F : Nat}
    (hF : F ≤ verifyLayerStack) : Ctx m0 (tA m0) a verifyLayerStack F := by
  have hA := pre_areas h
  refine ⟨pre_stack h, pre_rc h, ⟨?_, ?_, ?_⟩, (pre_ts h).footprint, hF⟩
  · have := areas_stack hA (w := ⟨tA m0, tstateBytes⟩) (by simp)
    exact this
  · have := pre_apart h (w := stackRegion m0 verifyLayerStack) (by simp) (r := a) (by simp)
    unfold NativeRustcX64.Apart
    simp only [stackRegion] at this
    omega
  · have := pre_apart h (w := ⟨tA m0, tstateBytes⟩) (by simp) (r := rcRegion) (by simp)
    unfold NativeRustcX64.Apart
    simp only [rcRegion] at this
    omega

/-- The body keeps the round constants for the transcript callees. -/
theorem Body.at_ (h : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hWo : ∀ q, W q → outs m0 q) {oc : Nat} (hoc : oc ≤ 3920) {d : MachineData}
    (hb : Body m0 W oc d) : At m0 (3920 - oc) d := by
  have g := geo_of h
  refine ⟨?_, hb.fr.kept, fun i hi ↦ hb.same _ fun hq ↦ chg_not_ro h (r := rcRegion) (by simp)
    (hq.elim .inl fun hq ↦ .inr (hWo _ hq))
    (NativeRustcVm.Transcript.inRange_off_self (N := 192) hi (by omega))⟩
  rw [hb.fr.sp]
  unfold stackBelow off frameBytes
  bv_omega

/-- A subrange of the claim is readable by a callee. -/
theorem claimSlice (h : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hWo : ∀ q, W q → outs m0 q) {mc : MachineData} (hb : Body m0 W 0 mc) {Sk : Nat}
    (hSk : 3920 + Sk ≤ verifyLayerStack) {o n : Nat} (ho' : o < 1144) (hon : o + n ≤ 1144) :
    NativeRustcVm.Mapped mc.dmem (cA m0 + BitVec.ofNat 64 o) n ∧
      NativeRustcVm.NoWrap (cA m0 + BitVec.ofNat 64 o) n ∧
      NativeRustcVm.Apart (cA m0 + BitVec.ofNat 64 o) n (stackBelow mc Sk) (Sk + 8) := by
  have g := geo_of h
  have hok := areas_ok (pre_areas h) (r := ⟨cA m0, claimBytes⟩) (.inl (by simp))
  have hap := areas_stack (pre_areas h) (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hc := g.hc
  have ho : (cA m0 + BitVec.ofNat 64 o).toNat = (cA m0).toNat + o :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  refine ⟨fun i hi ↦ ?_, by unfold NativeRustcVm.NoWrap; omega, ?_⟩
  · rw [NativeRustcVm.Transcript.off_add]
    exact hb.fr.kept _ (hok.1 _ (by change o + i < 1144; omega))
  · refine (ctx h (F := 3920) (by native_decide)).apart (hb.at_ h hWo (by native_decide)) hSk ?_
    unfold NativeRustcVm.Apart at hap ⊢
    change (cA m0).toNat + 1144 ≤ _ ∨ _ ≤ (cA m0).toNat at hap
    omega

/-- A stack-only callee preserves the locals and transcript. -/
theorem Body.leaf (h : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hWo : ∀ q, W q → outs m0 q) {mc d' : MachineData} (hb : Body m0 W 0 mc) {Sk : Nat}
    (hSk : 3920 + Sk ≤ verifyLayerStack) (hsv : Saved mc d') (hrsp : rspOf d' = rspOf mc + 8#64)
    (hso : SameOutside mc.dmem d'.dmem (InRange (stackBelow mc Sk) Sk)) :
    Body m0 W 8 d' ∧ FrSame m0 mc.dmem d'.dmem 8 3920 ∧
      ∀ s', TStateAt mc.dmem (tA m0) a s' → TStateAt d'.dmem (tA m0) a s' := by
  have g := geo_of h
  have hso' : SameOutside mc.dmem d'.dmem (fun q ↦ InRange (stackBelow mc Sk) Sk q ∨ False) :=
    NativeRustcVm.SameOutside.mono hso fun q hq ↦ .inl hq
  have hSk' : 3920 - 0 + Sk ≤ 5240 := stack_eq ▸ hSk
  refine ⟨Body.call g hWo hb (by native_decide) hsv hrsp hSk' hso' fun q hq ↦ hq.elim,
    frSame_call g hb hSk' hso' (by native_decide) (by native_decide) fun _ h ↦ h.elim, fun s' hts ↦ ?_⟩
  exact hts.frame hsv.2 (fun q hq ↦ (ctx h (F := 3920) (by native_decide)).stack_not_t
    ((ctx h (F := 3920) (by native_decide)).inRange_callee (hb.at_ h hWo (by native_decide)) hSk hq).1) hso

/-- The two scratch positions for the input weights are framed identically. -/
theorem Body.oldWeights (h : VerifyLayerPre a s c m0) {o : Nat} {d : MachineData}
    (hb : Body m0 (wFront m0) o d) :
    NativeRustcVm.KeccakGkr.WeightsAt d.dmem (oldWeights m0) c := by
  have g := geo_of h
  have hw := pre_w h
  have hn : (c.weights.toList.flatMap NativeRustcVm.ewBytes).length = 38400 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hw.1]; native_decide
  refine ⟨hw.1, fun i hi ↦ ?_⟩
  have hi' : i < 38400 := hn ▸ hi
  let o' := if reg m0 .rdx = 0 then 0 else 38400
  have ho : o' = 0 ∨ o' = 38400 := by dsimp [o']; split <;> simp
  have hpoint : (off (VerifyLayer.oldWeights m0) i).toNat = (sA m0).toNat + (o' + i) := by
    change (off (off (sA m0) o') i).toNat = _
    rw [NativeRustcVm.Transcript.off_off]
    exact g.sa (by omega)
  have heq : (off (sA m0) eqOff).toNat = (sA m0).toNat + 161280 := g.sa (by native_decide)
  have hN := g.hN; have htop := g.top; have hs := g.hs
  have hss := g.hss; have htsc := g.htsc
  refine (hb.same _ ?_).trans (hw.2 i hi)
  rintro (hst | ht | hE)
  · rw [Sym.inRange_iff (by rw [g.sbN, stack_eq]; omega), g.sbN, stack_eq, hpoint] at hst
    omega
  · change InRange (tA m0) 728 _ at ht
    rw [Sym.inRange_iff g.ht, hpoint] at ht
    omega
  · rw [Sym.inRange_iff (by rw [heq]; omega), hpoint, heq] at hE
    omega

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
