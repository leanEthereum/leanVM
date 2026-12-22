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
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g st)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    {todo : List HeapBlock} {dh : DataMem} (hrt : Rt c todo dh st.data.dmem) :
    Rt c todo dh st1.data.dmem ∧ Kept c.m0.dmem st1.data.dmem ∧
      ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a → st1.data.dmem.get? a = st.data.dmem.get? a := by
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨hrt.frame hk fun a hne ↦ ?_, hA.kept.trans hk, fun a ha ↦ hso a ha⟩
  exact (steady_lim he hrs hA.fixed hlim (Classical.byContradiction fun h ↦ hne (hso a h))).calm

/-- **The runtime's precondition at a call**: RSP the frame's base. -/
theorem rtpre_of (he : EntryHyp c x R) {σ : RtState} {d : MachineData} (hn : RtNow c σ d.dmem)
    (hk : Kept c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) : RtPre c.rt c.S σ d := by
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hlo : (rspOf d - BitVec.ofNat 64 c.S) = c.base - BitVec.ofNat 64 c.S := by rw [hrsp]
  refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ ?_⟩, hn.1, hn.2.1, fun p hp ho ↦ ?_,
    hn.2.2.1, fun l hl i hi hin ↦ ?_⟩
  · rw [hlo]
    exact hk _ (stack_byte he (by omega)).1
  · unfold scratchRet at hp
    rw [hlo] at hp
    obtain ⟨j, hj, rfl⟩ := inRange_exists (by unfold NoWrap; omega) hp
    obtain ⟨h1, h2⟩ := stack_byte he (j := j) (by omega)
    exact Ctx.not_fresh h1 h2 (hn.2.2.2 _ ho)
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

/-- **A call into the runtime is a `CallEff`**: the runtime's `RtPost` writing the call's ranges
`clim` (`Gc`) and fresh blocks `G`, RSP the frame's base, the runtime's memory fresh, the cut's
first six regions the entry's and its others (born) clear of the footprint. -/
theorem callEff_rt (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g st) {σ σ' : RtState} {Gc G : BitVec 64 → Prop}
    {d1 d2 : MachineData} (hpost : RtPost c.rt c.S σ σ' (fun a ↦ Gc a ∨ G a) d1 d2)
    (hown : ∀ a, σ.own a → c.Fresh a) (hk0 : Kept c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    {clim : List (Nat × Nat × Nat)} (hGc : ∀ a, Gc a → InLim (A.envAt c.k g st.data) clim a)
    (hG : ∀ a, G a → c.Fresh a)
    (hborn : ∀ r b n, 6 ≤ r → (A.envAt c.k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ Rc c σ G d1 (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt c.k g st.data) c.Out c.m0 B g' p clim (Rc c σ G d1) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h ↦ by
    rcases h with h | h | (h | h) | h
    · exact .inr (.inl (.inl h))
    · refine .inr (.inl (.inr (.inl ?_)))
      unfold scratch at h
      rwa [hrsp] at h
    · exact .inl (hGc a h)
    · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  rc a h := by
    have hf : ∀ a, c.Fresh a → c.Out a ∨ Unm c.m0 a := fun a h ↦ h.imp .inl id
    rcases h with h | h | h | h
    · exact hf a (hown a h)
    · exact .inl (.inr (.inl h))
    · exact hf a (hG a h)
    · refine .inr ?_
      unfold Unm
      cases h0 : c.m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk0 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  apart r b n hr i hi := by
    by_cases h6 : r < 6
    · have hh := held_base he hrs hlab hA h6 hr hi
      rintro (h | h | h | h)
      · exact hh.not_fresh (hown _ h)
      · exact hh.2.2 h
      · exact hh.not_fresh (hG _ h)
      · have := hk0 _ hh.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · exact hborn r b n (by omega) hr i hi
  kept := hpost.1.2
  saved := hpost.1.1

/-- **The runtime after a call** that gives back fresh blocks `G` and writes the call's steady
ranges `Gc`, its memory fresh before (`RtPost` or `RtPostW`). -/
theorem rtNow_post {σ σ' : RtState} {W : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hpost : RtPost c.rt c.S σ σ' W d1 d2) (hown : ∀ a, σ.own a → c.Fresh a)
    (hk0 : Kept c.m0.dmem d1.dmem)
    (hW : ∀ a, σ'.own a → W a → ¬ σ.own a → (d1.dmem.get? a).isSome → c.Fresh a) :
    RtNow c σ' d2.dmem := by
  obtain ⟨-, hinv, hla, -, hown', hgot⟩ := hpost
  refine ⟨hinv, hla, hgot, fun a ha ↦ ?_⟩
  by_cases hs : σ.own a
  · exact hown a hs
  by_cases hm : (d1.dmem.get? a).isNone
  · refine .inr ?_
    unfold Unm
    cases h0 : c.m0.dmem.get? a with
    | none => rfl
    | some _ =>
      have := hk0 a (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp hm] at this
      cases this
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
  obtain ⟨hl, hf, hd⟩ := ht.2 b hb
  refine ⟨hlive b hb, hf, fun i hi ↦ ?_⟩
  rw [← hd i hi]
  refine hso _ fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hn.2.1.1 b hl i hi h
  · exact below_not_fresh he h (hf i hi)
  · exact hW b hb i hi h
  · have := (hn.2.1.2.2 b hl).1 i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

end

end

end ProverX64V3Clmul.Shim
