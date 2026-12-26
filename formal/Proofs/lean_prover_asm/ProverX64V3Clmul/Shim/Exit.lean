module

public import ProverX64V3Clmul.Shim.Facts

/-!
# `leanvm_prover_prove`: the return

`exit_with`, `exit_final`: a `ret` leaf of a cut past `start` (the frame, the input, the output and its
`length` and `fault_pc` words `66` and `67` as `mk` gives them) is the entry's end (`Final`), given
the status in RAX, the words and the buffer's bytes `W` says.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- No heap part of the frame: what the entry's callees write is outer memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

section Geo
variable [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop}

theorem EntryHyp.rsp (he : EntryHyp c x R) :
    frameSize + c.S ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨he.stack.1, he.stack.2.1⟩

theorem Ctx.base_toNat (he : EntryHyp c x R) :
    c.base.toNat = (rspOf c.m0).toNat - frameSize := by
  have := he.rsp
  unfold Ctx.base
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of the frame is the entry's stack. -/
theorem frame_stack (he : EntryHyp c x R) {a : BitVec 64} (h : InRange c.base frameSize a) :
    c.Stack a := by
  have := he.rsp
  have hb := Ctx.base_toNat he
  unfold Ctx.Stack
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

/-- A byte of the callees' stack is the entry's stack. -/
theorem below_stack (he : EntryHyp c x R) {a : BitVec 64} (h : c.Below a) : c.Stack a := by
  have := he.rsp
  have hb := Ctx.base_toNat he
  unfold Ctx.Stack
  unfold Ctx.Below at h
  have hbs : (c.base - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - frameSize - c.S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [inRange_iff (by omega), hbs] at h
  rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The output's region (2) of a cut past `start` is at the output's address. -/
theorem base2 {A : Cut2} (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 frameSize g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).regions[2]? = some (c.outp, 32) := by
  show (A.regions g)[2]? = _
  rw [Cut.regions_get, hA2]
  simp only [Option.map_some]
  rw [hfx.regs .rsi]
  rfl

omit [Host] in
/-- The frame's region (0) of a cut past `start` is at the frame's base. -/
theorem base0 {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 frameSize g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).regions[0]? = some (c.base, frameSize + 8) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, hA0]
  simp only [Option.map_some]
  rw [hfx.base_eq]
  rfl

end Geo

/-- The 8 bytes of a word. -/
theorem natAt_of_bytes {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 64)
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 v) i)) :
    NatAt (fun _ ↦ True) d a 8 v := by
  refine ⟨by simpa using hv, fun i hi ↦ ?_, fun _ _ ↦ trivial⟩
  simp only [leBytes, List.length_map, List.length_range] at hi
  rw [h i hi]
  simp only [leBytes, List.getElem_map, List.getElem_range, byteOf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]
  congr 1
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat', show (256 : Nat) ^ i = 2 ^ (8 * i) by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]]
  omega


section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {c : Ctx} {x : Input} {R : BitVec 64 → Prop}

/-- A dirty byte of a cut past `start`: the frame or the output's `length` and `fault_pc`. -/
theorem dirty0_final (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 frameSize g) {d : MachineData} {ret : BitVec 64} {a : BitVec 64}
    (h : InLim (A.env g d ret) dirty0 a) :
    OutRegion c.outp c.buf c.cap 1 a ∨ c.Stack a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [dirty0, List.mem_cons, List.mem_nil_iff, or_false] at hq
  have hnwO := he.noWrap (c.outp, 32) (by simp [Ctx.objs])
  have hrs := he.rsp
  have hbt := Ctx.base_toNat he
  rcases hq with rfl | rfl
  · rw [base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    refine .inr (frame_stack he ?_)
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · rw [base2 hA2 hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only at hnwO h1 h2
    unfold NoWrap at hnwO
    refine .inl (.inl ?_)
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The return**: a `ret` leaf of a cut `A` past `start` (writing nothing) is the entry's end,
given the direction flag clear at the cut, and `EntryPost` from the output's words `L` and `F`
(ghosts `66` and `67`) and the memory the cut's. -/
theorem exit_with (he : EntryHyp c x R) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g st (rtRel c.σ₀.own)) (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    (hw : ∀ w ∈ outW, w ∈ A.words) {S : SState} {a : Sym}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hdf : st.data.df = false)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt c.k g st.data)))
    (hok : exitOk frameSize A.toCut S a [] = true) {L F : Nat}
    (h66 : g 66 = BitVec.ofNat 64 L) (h67 : g 67 = BitVec.ofNat 64 F)
    (hlt : L < 2 ^ 64 ∧ F < 2 ^ 64)
    (hpost : OutputWritten st'.data.dmem c.outp L F →
      (∀ p, st'.data.dmem.get? p = st.data.dmem.get? p) → EntryPost C x c.outp c.buf c.cap st'.data) :
    Final C c x st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hwl : writesWithin S [] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    (hm.sameOutside_within hA.wf hwl) p not_inLim_nil
  have hknown : ∀ w ∈ outW, ∀ i < w.n, st'.data.dmem.get?
      ((A.envAt c.k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (A.envAt c.k g st.data)) i) := fun w hw' i hi ↦ by
    rw [hsame]
    exact hA.m.known w (hw w hw') i hi
  have hb2 : (A.envAt c.k g st.data).base 2 = c.outp :=
    Env.base_eq (base2 hA2 hA.fixed st.data _)
  have hout : OutputWritten st'.data.dmem c.outp L F := by
    refine ⟨natAt_of_bytes hlt.1 fun i hi ↦ ?_, natAt_of_bytes hlt.2 fun i hi ↦ ?_⟩
    · have := hknown ⟨2, 16, 8, .var 66⟩ (by simp [outW]) i hi
      rw [hb2, ← addr_add] at this
      rw [this]
      show some (byteOf (g 66) i) = _
      rw [h66]
    · have := hknown ⟨2, 24, 8, .var 67⟩ (by simp [outW]) i hi
      rw [hb2, ← addr_add] at this
      rw [this]
      show some (byteOf (g 67) i) = _
      rw [h67]
  refine .inl ⟨h1, h2, ⟨h3.regs, h3.kept.off⟩, hm.df.trans hdf, hpost hout hsame, h4.mono fun q hq ↦ ?_⟩
  rcases hq with hq | hq | hq | hq
  · rw [hdirty, List.append_nil] at hq
    rcases dirty0_final he hA0 hA2 hA.fixed hq with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact hq.elim
  · rcases hq with hq | hq | hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inl (below_stack he hq))
    · exact .inl (.inr (by simpa using hq))
  · exact .inr (.inr (.inr hq))

/-- **The return past `start`'s success**: `exit_with` for the run's writes `W`, given the status
and the buffer's bytes. -/
theorem exit_final (he : EntryHyp c x R) {r : Run} (hr : RunOk PR c x r) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g st (rtRel c.σ₀.own)) (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    (hw : ∀ w ∈ outW, w ∈ A.words) {S : SState} {a : Sym}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hdf : st.data.df = false)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt c.k g st.data)))
    (hok : exitOk frameSize A.toCut S a [] = true)
    (h66 : g 66 = BitVec.ofNat 64 (r.W C c x).length)
    (h67 : g 67 = BitVec.ofNat 64 (r.W C c x).faultPc)
    (hlt : (r.W C c x).length < 2 ^ 64 ∧ (r.W C c x).faultPc < 2 ^ 64)
    (hst : status st'.data = (r.W C c x).status)
    (hbytes : ∀ bs, (r.W C c x).bytes = some bs → BytesAt st.data.dmem c.buf bs) :
    Final C c x st' :=
  exit_with he hA hA0 hA2 hdirty hw hm hdf hpc hok h66 h67 hlt fun hout hsame ↦
    entryPost_of hr hst hout fun bs hbs i hi ↦ by
      rw [hsame]
      exact hbytes bs hbs i hi

end

end

end ProverX64V3Clmul.Shim
