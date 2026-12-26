module

public import ProverX64V3Clmul.Shim.Regions

/-!
# `leanvm_prover_prove`: its calls into the runtime

- `leaf_rt`: a walk's leaf from a cut, writing the frame or the output's words (`limOk`), keeps the
  runtime (`Rt`) and the entry's data memory;
- `rtpre_of`: the runtime's precondition at a call, RSP the frame's base;
- `callEff_rt`: a call's `RtPost` is the `CallEff` the cut rule takes, its footprint the runtime's
  memory, the callees' stack, the blocks given back and memory that was not data memory;
- `rtNow_post`: the runtime's state after a call that gives back fresh blocks;
- `todo_post`: the blocks still to give back after it.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement

@[expose] public section

/-- The ranges a leaf writes: in the frame (region 0) or the output's words (region 2), within
them. -/
def limOk (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 || (q.1 == 2 && decide (16 ≤ q.2.1))) && decide (q.2.2 ≤ sizeAt A.toCut q.1)

section
variable [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop}

/-- A frame byte is steady. -/
theorem steady_frame (he : EntryHyp c x R) {i : Nat} (hi : i < frameSize + 8) :
    c.Steady (c.base + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := held_frame he hi
  refine ⟨h1, h2, h3, fun l hl j hj heq ↦ ?_⟩
  have hg := he.gotApart _ objs_stack l hl j hj
  apply hg
  dsimp only
  rw [← heq]
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  rw [inRange_iff (by omega), hs, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A byte of the output's struct is steady. -/
theorem steady_outp (he : EntryHyp c x R) {i : Nat} (hi : i < 32) :
    c.Steady (c.outp + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := held_outp he hi
  refine ⟨h1, h2, h3, fun l hl j hj heq ↦ ?_⟩
  have hg := he.gotApart (c.outp, 32) (by simp [Ctx.objs]) l hl j hj
  apply hg
  dsimp only
  rw [← heq]
  exact inRange_of (he.noWrap (c.outp, 32) (by simp [Ctx.objs])) hi

/-- A byte of the buffer is steady. -/
theorem steady_buf (he : EntryHyp c x R) {a : BitVec 64} (h : InRange c.buf c.cap a)
    (hmap : (c.m0.dmem.get? a).isSome) : c.Steady a := by
  have hnw : NoWrap c.buf c.cap := he.noWrap (c.buf, c.cap) (by simp [Ctx.objs])
  obtain ⟨j, hj, rfl⟩ := inRange_exists hnw h
  have hap : Apart (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) c.buf c.cap := by
    have hp := he.apart
    simp only [Ctx.objs] at hp
    exact (List.pairwise_cons.mp hp).1 (c.buf, c.cap) (by simp)
  refine ⟨hmap, he.notOwn (c.buf, c.cap) (by simp [Ctx.objs]) j hj, fun hB ↦ ?_,
    fun l hl i hi heq ↦ he.gotApart (c.buf, c.cap) (by simp [Ctx.objs]) l hl i hi ?_⟩
  · have := he.rsp
    have hs := stack_toNat he
    unfold Ctx.Below at hB
    unfold Apart at hap
    unfold NoWrap at hnw
    rw [inRange_iff (by omega), hs, toNat_add_ofNat _ _ (by omega)] at hB
    omega
  · rw [← heq]
    exact inRange_of hnw hj

/-- A byte a leaf writes (`limOk`) is steady. -/
theorem steady_lim (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true) {a : BitVec 64}
    (h : InLim (A.env g d ret) lim a) : c.Steady a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hql := List.all_eq_true.mp hlim q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hql
  obtain ⟨hr, hsz⟩ := hql
  have hA0 : A.rs[0]? = some (17, frameSize + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 6 by decide), hrs]; rfl
  have hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32) := by
    rw [← List.getElem?_take_of_lt (show 2 < 6 by decide), hrs]; rfl
  rcases hr with hr | ⟨hr, h16⟩
  · rw [hr, base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hr] at hsz
    have hs0 : sizeAt A.toCut 0 = frameSize + 8 := by simp [sizeAt, hA0]
    rw [hs0] at hsz
    obtain ⟨j, hj, rfl⟩ := addr_of_range (show c.base.toNat ≤ a.toNat by omega)
      (show a.toNat < c.base.toNat + (frameSize + 8) by omega)
    exact steady_frame he hj
  · rw [hr, base2 hA2 hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hr] at hsz
    have hs2 : sizeAt A.toCut 2 = 32 := by simp [sizeAt, hA2]
    rw [hs2] at hsz
    obtain ⟨j, hj, rfl⟩ := addr_of_range (show c.outp.toNat ≤ a.toNat by omega)
      (show a.toNat < c.outp.toNat + 32 by omega)
    exact steady_outp he hj

/-- **A leaf keeps the runtime**: writing steady bytes only, it keeps `Rt` and the data memory. -/
theorem leaf_rt (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g st (rtRel c.σ₀.own))
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    {todo : List HeapBlock} {dh : DataMem} (hrt : Rt c todo dh st.data.dmem) :
    Rt c todo dh st1.data.dmem ∧ KeptRel (rtRel c.σ₀.own) c.m0.dmem st1.data.dmem ∧
      ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a → st1.data.dmem.get? a = st.data.dmem.get? a := by
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨hrt.frame hk fun a hne ↦ ?_, hA.kept.trans hk, fun a ha ↦ hso a ha⟩
  exact (steady_lim he hrs hA.fixed hlim (Classical.byContradiction fun h ↦ hne (hso a h))).calm

/-- A byte of the stack below a call entered at the frame's base, or its return address, is not fresh. -/
theorem stackRet_not_fresh (he : EntryHyp c x R) {d : MachineData} (hrsp : rspOf d = c.base) {p : BitVec 64}
    (hp : scratchRet d c.S p) : ¬ c.Fresh p := by
  have := he.rsp
  have hs := stack_toNat he
  unfold scratchRet at hp
  rw [show (rspOf d - BitVec.ofNat 64 c.S) = c.base - BitVec.ofNat 64 c.S by rw [hrsp]] at hp
  obtain ⟨j, hj, rfl⟩ := inRange_exists (by unfold NoWrap; omega) hp
  obtain ⟨h1, h2⟩ := stack_byte he (j := j) (by omega)
  exact Ctx.not_fresh h1 h2

/-- **The runtime's precondition at a call**: RSP the frame's base. -/
theorem rtpre_of (he : EntryHyp c x R) {σ : RtState} {d : MachineData} (hn : RtNow c σ d.dmem)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) : RtPre c.rt c.S σ d := by
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hlo : (rspOf d - BitVec.ofNat 64 c.S) = c.base - BitVec.ofNat 64 c.S := by rw [hrsp]
  refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ ?_⟩, hn.1, hn.2.1, fun p hp ho ↦ ?_,
    hn.2.2.1, fun l hl i hi hin ↦ ?_⟩
  · rw [hlo]
    exact hk.getRt (stack_byte he (by omega)).2 (stack_byte he (by omega)).1
  · exact stackRet_not_fresh he hrsp hp (hn.2.2.2 _ ho)
  · unfold scratchRet at hin
    rw [hlo] at hin
    apply he.gotApart _ objs_stack l hl i hi
    dsimp only
    rw [inRange_iff (by omega), hs] at hin ⊢
    omega

/-- A callee's footprint: the runtime's memory at `σ`, the callees' stack, the blocks `G` it gives
back, memory that was not data memory in `d1`. -/
def Rc (c : Ctx) (σ : RtState) (G : BitVec 64 → Prop) (d1 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ c.Below a ∨ G a ∨ (d1.dmem.get? a).isNone

/-- **A call into the runtime is a `CallEff`**: the runtime's `RtPost` writing `W`, RSP the frame's base, the runtime's memory fresh, the cut's
first six regions the entry's and its others (born) clear of the footprint. `W` is the call's
ranges `clim` or the fresh blocks `G`. -/
theorem callEff_rt_give (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g st (rtRel c.σ₀.own)) {σ σ' : RtState} {W G Gr : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPostGive c.rt c.S σ σ' W Gr d1 d2)
    (hown : ∀ a, σ.own a → c.Fresh a) (hk0 : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    {clim : List (Nat × Nat × Nat)} (hW : ∀ a, W a → InLim (A.envAt c.k g st.data) clim a ∨ G a)
    (hG : ∀ a, G a → c.Fresh a) (hGr : ∀ a, Gr a → G a)
    (hborn : ∀ r b n, 6 ≤ r → (A.envAt c.k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ Rc c σ G d1 (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt c.k g st.data) c.Out c.m0 B g' p clim (Rc c σ G d1) d1 d2 (rtRel c.σ₀.own) where
  frame := hpost.2.2.2.1.mono fun a h ↦ by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · refine .inr (.inl (.inr (.inl ?_)))
      unfold scratch at h
      rwa [hrsp] at h
    · rcases hW a h with h | h
      · exact .inl h
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  rc a h := by
    have hf : ∀ a, c.Fresh a → c.Out a ∨ Unm c.m0 a := fun a h ↦ h.imp .inl id
    rcases h with h | h | h | h
    · exact hf a (hown a h)
    · exact .inl (.inr (.inl h))
    · exact hf a (hG a h)
    · exact (hk0.isNoneRt h).imp .inl id
  apart r b n hr i hi := by
    by_cases h6 : r < 6
    · have hh := held_base he hrs hlab hA h6 hr hi
      rintro (h | h | h | h)
      · exact hh.not_fresh (hown _ h)
      · exact hh.2.2 h
      · exact hh.not_fresh (hG _ h)
      · have := hk0.getRt hh.2.1 hh.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · exact hborn r b n (by omega) hr i hi
  kept := hpost.keepGive.map_rt (f := fun R a ↦ Rc c σ G d1 a ∧ (R a ∨ Unm c.m0 a)) fun a h ↦
    h.elim (fun h ↦ ⟨.inl h, hown a h⟩) fun h ↦ ⟨.inr (.inr (.inl (hGr a h))), hG a (hGr a h)⟩
  saved := hpost.1.1

/-- `callEff_rt_give` of a call that releases nothing but the runtime's own memory. -/
theorem callEff_rt (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g st (rtRel c.σ₀.own)) {σ σ' : RtState} {W G : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPost c.rt c.S σ σ' W d1 d2)
    (hown : ∀ a, σ.own a → c.Fresh a) (hk0 : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    {clim : List (Nat × Nat × Nat)} (hW : ∀ a, W a → InLim (A.envAt c.k g st.data) clim a ∨ G a)
    (hG : ∀ a, G a → c.Fresh a)
    (hborn : ∀ r b n, 6 ≤ r → (A.envAt c.k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ Rc c σ G d1 (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt c.k g st.data) c.Out c.m0 B g' p clim (Rc c σ G d1) d1 d2 (rtRel c.σ₀.own) :=
  callEff_rt_give he hrs hlab hA (hpost.give fun _ ↦ False) hown hk0 hrsp hW hG (fun _ h ↦ h.elim) hborn

/-- **The runtime after a call** that gives back fresh blocks `G` and writes the call's steady
ranges `Gc`, its memory fresh before (`RtPost` or `RtPostW`). -/
theorem rtNow_post {σ σ' : RtState} {W Gr : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hpost : RtPostGive c.rt c.S σ σ' W Gr d1 d2) (hown : ∀ a, σ.own a → c.Fresh a)
    (hk0 : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem)
    (hW : ∀ a, σ'.own a → W a → ¬ σ.own a → (d1.dmem.get? a).isSome → c.Fresh a) :
    RtNow c σ' d2.dmem := by
  obtain ⟨-, hinv, hla, -, hown', hgot, -⟩ := hpost
  refine ⟨hinv, hla, hgot, fun a ha ↦ ?_⟩
  by_cases hs : σ.own a
  · exact hown a hs
  by_cases hm : (d1.dmem.get? a).isNone
  · exact hk0.isNoneRt hm
  · rcases hown' a ha with h | h | h
    · exact absurd h hs
    · exact absurd h hm
    · exact hW a ha h hs (by simpa using hm)

/-- **The blocks still to give back after a call**: live at `σ'` (`hlive`), their bytes none of
the footprint (live at `σ`, so not the runtime's; fresh, so not the callees' stack; apart from the
blocks the call gives back; data memory). -/
theorem todo_post (he : EntryHyp c x R) {σ σ' : RtState} {todo : List HeapBlock} {dh : DataMem}
    {d1 d2 : MachineData} (hn : RtNow c σ d1.dmem) (ht : TodoOk c σ todo dh d1.dmem)
    {W : BitVec 64 → Prop} (hso : SameOutside d1.dmem d2.dmem (fun a ↦ σ.own a ∨ c.Below a ∨ W a ∨
      (d1.dmem.get? a).isNone))
    (hlive : ∀ b ∈ todo, b ∈ σ'.live)
    (hW : ∀ b ∈ todo, ∀ i < b.2, ¬ W (b.1 + BitVec.ofNat 64 i)) : TodoOk c σ' todo dh d2.dmem := by
  refine ⟨ht.1, fun b hb ↦ ?_⟩
  obtain ⟨hl, hf, hd, hpos⟩ := ht.2 b hb
  refine ⟨hlive b hb, hf, fun i hi ↦ ?_, hpos⟩
  rw [← hd i hi]
  refine hso _ fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hn.2.1.1 b hl i hi h
  · exact below_not_fresh he h (hf i hi)
  · exact hW b hb i hi h
  · have := (hn.2.1.2.2 b hl).1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The frame's bytes from offset `o` as a callee's object**: data memory, not wrapping, none of
the runtime's, off the call's stack (past the return address). -/
theorem callerObj_frame (he : EntryHyp c x R) {σ : RtState} {d : MachineData}
    (hn : RtNow c σ d.dmem) (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) {o n : Nat}
    (ho : 8 ≤ o) (hn0 : 0 < n) (hn' : o + n ≤ frameSize + 8) :
    CallerObjs σ d c.S [(c.base + BitVec.ofNat 64 o, n)] := by
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  have := he.rsp
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [addr_add]
    exact hk.getRt (held_frame he (by omega)).2.1 (held_frame he (by omega)).1
  · rw [addr_add] at h
    exact (held_frame he (by omega)).not_fresh (hn.2.2.2 _ h)
  · unfold scratchRet at h
    rw [hrsp, addr_add, inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_sub, BitVec.toNat_ofNat, toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- A byte a leaf writes (`limOk`) is the frame's or the output's. -/
theorem lim_cases (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true) {a : BitVec 64}
    (h : InLim (A.env g d ret) lim a) :
    InRange c.base (frameSize + 8) a ∨ InRange c.outp 32 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hql := List.all_eq_true.mp hlim q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hql
  obtain ⟨hr, hsz⟩ := hql
  have hA0 : A.rs[0]? = some (17, frameSize + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 6 by decide), hrs]; rfl
  have hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32) := by
    rw [← List.getElem?_take_of_lt (show 2 < 6 by decide), hrs]; rfl
  have := he.rsp
  have hbt := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  rcases hr with hr | ⟨hr, -⟩
  · rw [hr, base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hs0 : sizeAt A.toCut 0 = frameSize + 8 := by simp [sizeAt, hA0]
    rw [hr, hs0] at hsz
    refine .inl ?_
    rw [inRange_iff (by omega)]
    omega
  · rw [hr, base2 hA2 hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hs2 : sizeAt A.toCut 2 = 32 := by simp [sizeAt, hA2]
    rw [hr, hs2] at hsz
    have hnw : NoWrap c.outp 32 := he.noWrap (c.outp, 32) (by simp [Ctx.objs])
    unfold NoWrap at hnw
    refine .inr ?_
    rw [inRange_iff hnw]
    omega

/-- The buffer's bytes are neither the frame's nor the output's. -/
theorem buf_apart (he : EntryHyp c x R) {a : BitVec 64} (h : InRange c.buf c.cap a) :
    ¬ InRange c.base (frameSize + 8) a ∧ ¬ InRange c.outp 32 a := by
  have hp := he.apart
  have hnw := he.noWrap
  simp only [Ctx.objs, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq] at hp hnw
  obtain ⟨⟨-, -, -, hSB⟩, ⟨-, -, -⟩, ⟨-, hOB⟩, -, -⟩ := hp
  obtain ⟨-, -, hnO, -, hnB⟩ := hnw
  have := he.rsp
  have hbt := Ctx.base_toNat he
  have hs := stack_toNat he
  have hfs : frameSize = 912 := rfl
  unfold Apart at hSB hOB
  unfold NoWrap at hnO hnB
  rw [inRange_iff hnB] at h
  rw [inRange_iff (by omega), inRange_iff hnO]
  omega

/-- **A steady byte outside a call's writes `W`** is kept by its `RtPost`. -/
theorem steady_post {σ σ' : RtState} {W Gr : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPostGive c.rt c.S σ σ' W Gr d1 d2) (hown : ∀ a, σ.own a → c.Fresh a)
    (hk0 : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base) {a : BitVec 64} (hs : c.Steady a)
    (hW : ¬ W a) : d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.2.2.2.1 a fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hs.calm.1 (hown a h)
  · unfold scratch at h
    rw [hrsp] at h
    exact hs.2.2.1 h
  · exact hW h
  · have := hk0.getRt hs.2.1 hs.1
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A byte of the buffer's first `cap` is steady. -/
theorem steady_buf' (he : EntryHyp c x R) {i : Nat} (hi : i < c.cap) :
    c.Steady (c.buf + BitVec.ofNat 64 i) := by
  have hnw : NoWrap c.buf c.cap := he.noWrap (c.buf, c.cap) (by simp [Ctx.objs])
  obtain ⟨-, -, -, -, hb⟩ := he.output
  have hm := (hb (by omega)).2.2.1
  exact steady_buf he (inRange_of hnw hi) (hm i (by omega))

/-- **The buffer's bytes across a leaf.** -/
theorem buf_leaf (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true) {d1 d2 : DataMem}
    (hsame : ∀ a, ¬ InLim (A.env g d ret) lim a → d2.get? a = d1.get? a) {bs : List UInt8}
    (hlen : bs.length ≤ c.cap) (hb : BytesAt d1 c.buf bs) : BytesAt d2 c.buf bs := fun i hi ↦ by
  have hnw : NoWrap c.buf c.cap := he.noWrap (c.buf, c.cap) (by simp [Ctx.objs])
  rw [hsame _ fun h ↦ ?_]
  · exact hb i hi
  · have hin := inRange_of hnw (show i < c.cap by omega)
    rcases lim_cases he hrs hfx hlim h with h' | h'
    · exact (buf_apart he hin).1 h'
    · exact (buf_apart he hin).2 h'

/-- **The buffer's bytes across a call** that writes none of them. -/
theorem buf_post (he : EntryHyp c x R) {σ σ' : RtState} {W Gr : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPostGive c.rt c.S σ σ' W Gr d1 d2) (hown : ∀ a, σ.own a → c.Fresh a)
    (hk0 : KeptRel (rtRel c.σ₀.own) c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    (hW : ∀ i < c.cap, ¬ W (c.buf + BitVec.ofNat 64 i)) {bs : List UInt8} (hlen : bs.length ≤ c.cap)
    (hb : BytesAt d1.dmem c.buf bs) : BytesAt d2.dmem c.buf bs := fun i hi ↦ by
  rw [steady_post hpost hown hk0 hrsp (steady_buf' he (by omega)) (hW i (by omega))]
  exact hb i hi

end

end

end ProverX64V3Clmul.Shim
