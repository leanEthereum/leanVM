module

public import ProverX64V3Clmul.Pool.Leaves.Props
public import ProverX64V3Clmul.Pool.Leaves.Walks
public meta import ProverX64V3Clmul.Pool.Leaves.Walks

/-!
# `build_leaves`' trampoline: from the entry to the claim's first task

`entry_at`: the entry is at the cut `entry`. `to_head`: the claim is not empty, so the walks from
the entry, `k21` and `k24` reach the task loop's head at the claim's first task (`Ph`).

- `frame_apart`: a range off the claim's stack is apart from the frame;
- `fresh_in`: an edge's new regions, of input bytes, are fresh (`Fresh2`);
- `Ok.frameWrites`: a leaf that writes only the frame keeps the runtime and the output.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The entry's label regions. -/
abbrev labs0 : List (Label × Nat) := [(gotLabel "memcpy", 8), (oneL, 24)]

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (x : Ctx) : Nat → BitVec 64 := entryG x.m0 fsz labs0

end

public section

theorem entry_rs : entry.rs = [(17, fsz + 8), (5, 8), (18, 8), (19, 24)] := rfl
theorem memcpy_mem : "memcpy" ∈ runtimeSyms := by decide

theorem writes_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem writes_call {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {S : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S lim clim cp = true) : writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- Region `0` of a cut whose first region is the frame. -/
theorem region0 {c : Cut2} (hr : c.rs[0]? = some (17, fsz + 8)) {g : Nat → BitVec 64} {b : BitVec 64}
    {n : Nat} (hb : (c.regions g)[0]? = some (b, n)) : b = g 17 ∧ n = fsz + 8 := by
  rw [Cut.regions_get, hr] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

section
variable [Host] {x : Ctx}

theorem g0_17 : g0 x 17 = x.fb := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_5 (hx : Ok x) : g0 x 5 = x.y.data := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide), ← hx.rdi]; exact fixedG_reg x.m0 fsz .rdi

theorem g0_18 : g0 x 18 = gotAddr "memcpy" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_19 : g0 x 19 = addrOf oneL := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

/-- Byte `i` of the frame is on the claim's stack. -/
theorem Ok.frameByte (hx : Ok x) {i : Nat} (hi : i < fsz + 8) :
    (x.fb + BitVec.ofNat 64 i).toNat = x.fb.toNat + i ∧ scratchRet x.m0 x.S (x.fb + BitVec.ofNat 64 i) := by
  have := hx.fb_toNat
  have := hx.rsp_toNat
  have := hx.big
  have e : (x.fb + BitVec.ofNat 64 i).toNat = x.fb.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨e, hx.frameRet (by omega) (by omega)⟩

theorem Ok.frameNoWrap (hx : Ok x) : NoWrap x.fb (fsz + 8) := by
  have := hx.fb_toNat
  have := hx.rsp_toNat
  have := hx.big
  unfold NoWrap; omega

/-- The claim's stack is data memory at the entry. -/
theorem Ok.stackMapped (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) :
    (x.m0.dmem.get? p).isSome := by
  have hs := hx.stack
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  exact hs.2.2 j hj

/-- **A range off the claim's stack is apart from the frame.** -/
theorem frame_apart (hx : Ok x) {b : BitVec 64} {n : Nat} (hnw : NoWrap b n) (hn : 0 < n)
    (hoff : ∀ i < n, ¬ scratchRet x.m0 x.S (b + BitVec.ofNat 64 i)) : Apart x.fb (fsz + 8) b n :=
  ProverAsm.Runtime.LibcWitness.apart_of_disjoint hx.frameNoWrap hnw hn fun i hi j hj e ↦
    hoff j hj (e ▸ (hx.frameByte (by omega : i < fsz + 8)).2)

/-- **New regions of input bytes are fresh**: at an edge to `B`, whose only writable region is
the frame and whose regions from `p` on are input bytes not wrapping. -/
theorem fresh_in (hx : Ok x) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {p : Nat}
    (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d.dmem) (hro : ∀ r < B.rs.length, r ∉ B.ro → r = 0) (hborn : B.born = [])
    (hr0 : B.rs[0]? = some (17, fsz + 8)) (h17 : g' 17 = x.fb) (hp : 1 ≤ p)
    (hnew : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, x.y.inputs (b + BitVec.ofNat 64 i)) :
    Fresh2 x.m0 d x.Out B g' p := by
  intro r hr b n hb
  obtain ⟨hn, hnw, hin⟩ := hnew r hr b n hb
  refine ⟨fun i hi ↦ hk.getRt (hx.inputOff (hin i hi)).2.2.1.1 (hx.inputOff (hin i hi)).1, hnw, fun r2 b2 n2 hne hb2
      hro2 ↦ ?_,
    fun _ i hi ↦ hx.inputNotOut (hin i hi), fun h ↦ by rw [hborn] at h; cases h⟩
  have hr2 : r2 = 0 := by
    rcases hro2 with h | h
    · exact absurd (hro r (regions_lt (B := B.toCut) hb) h) (by omega)
    · exact hro r2 (regions_lt (B := B.toCut) hb2) h
  subst hr2
  obtain ⟨rfl, rfl⟩ := region0 hr0 hb2
  rw [h17]
  have := frame_apart hx hnw hn fun i hi ↦ (hx.inputOff (hin i hi)).2.1
  unfold Apart at this ⊢
  omega

/-- **A leaf that writes only the frame**: memory changes only on the claim's stack. -/
theorem Ok.frameWrites {k : Nat} (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hr0 : c.rs[0]? = some (17, fsz + 8))
    {S : SState} {d' : MachineData} (hm : Match (c.envAt k g st.data) S d') (hw : writesWithin S limF = true) :
    SameOutside st.data.dmem d'.dmem (scratchRet x.m0 x.S) ∧ Kept st.data.dmem d'.dmem := by
  have h17 : g 17 = x.fb := by
    have := hA.fixed.base
    simp only [Ctx.fb, Ctx.rsp0]
    rw [← this, BitVec.add_sub_cancel]
  refine ⟨(hm.sameOutside_within hA.wf hw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_,
    hm.kept_ro hA.wf⟩
  simp only [List.mem_singleton] at hq
  subst hq
  obtain ⟨rfl, rfl⟩ := region0 hr0 hb
  rw [h17] at h1 h2
  exact hx.frameRet (by simp only at h1; omega) (by simp only at h2; omega)

/-- A stack byte is off the runtime and was data memory. -/
theorem Ok.stackOff (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) :
    ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p := by
  have hoff := hx.offRt p (.inr hp)
  refine ⟨hoff.1, fun hu ↦ ?_, hoff⟩
  have := hx.stackMapped hp
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A stack byte is still data memory: no call releases it. -/
theorem Ok.stackKept (hx : Ok x) {d : DataMem} (hk : KeptRel (rtRel x.σ0.own) x.m0.dmem d) {p : BitVec 64}
    (hp : scratchRet x.m0 x.S p) : (d.get? p).isSome :=
  hk.getRt (hx.stackOff hp).1 (hx.stackMapped hp)

/-- **Stack writes keep the runtime and the output's bytes.** -/
theorem Ok.stackKeep (hx : Ok x) {d d' : MachineData} (hs : SameOutside d.dmem d'.dmem (scratchRet x.m0 x.S))
    (hk : Kept d.dmem d'.dmem) (hrt : Rt x d) :
    Rt x d' ∧ ∀ q, x.y.Out q → d'.dmem.get? q = d.dmem.get? q :=
  ⟨ProverAsm.Witness.X64.Tramp.RtNow.frame hrt hk hs fun _ h ↦ hx.stackOff h,
    fun q hq ↦ hs q fun h ↦ hx.apart q h (.inr hq)⟩

/-- **The frame's dirty range carries over** an edge or a call whose source's dirty ranges, the
leaf's and the callee's ranges are in the frame's `[0, fsz)`, to a cut whose dirty range is that. -/
theorem cov_frame {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData} {lim : List (Nat × Nat × Nat)}
    {k : Nat} (hA0 : A.rs[0]? = some (17, fsz + 8)) (hB0 : B.rs[0]? = some (17, fsz + 8))
    (hBd : B.dirty = [(0, 0, fsz)]) (h17 : g' 17 = g 17)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ fsz) {a : BitVec 64}
    (h : InLim (A.envAt k g d) lim a) : InLim (B.envAt k g' d') B.dirty a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq2⟩ := hlim q hq
  rw [hq0] at hb
  obtain ⟨rfl, rfl⟩ := region0 hA0 hb
  rw [hBd]
  refine ⟨(0, 0, fsz), List.mem_singleton_self _, g' 17, fsz + 8, ?_, ?_, ?_⟩
  · show (B.regions g')[0]? = _
    rw [Cut.regions_get, hB0]; rfl
  · simp only; rw [h17]; omega
  · simp only; rw [h17]; omega

end

end

end ProverX64V3Clmul.Pool.Leaves
