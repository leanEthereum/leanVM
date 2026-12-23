module

public import ProverX64V3Clmul.Shim.Start.Inv
public import ProverX64V3Clmul.Shim.Exit
public import ProverX64V3Clmul.Shim.Kept

/-!
# `start`'s return

`exit_final`: a `ret` leaf of a cut past phase A (the frame, `res`, the input, the output and its
zeroed `length` and `fault_pc`, `mk`'s layout), writing at most `res`, is the run's end (`Final`),
given the runtime's state at the return (`RtNow`) and `StartPost`. It derives `start`'s
`RtPostW` over the whole call: the frame and the callees' stack are the call's scratch stack, the
slot and the output's words its writes `W`, the runtime's memory and what was not data memory the
runtime's.

`startPost_of`: `StartPost` from the input (`SHyp`) and what the slot holds for `start`'s result on
an oracle (`StartRes`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr

@[expose] public section

/-- **What the slot holds for `start`'s result** on the oracle `o`, the runtime from `σ` at the
call `m` to `σ'`, memory `d'`: `StartPost`'s case split. -/
def StartRes (c : SC) (o : List Bool) (σ' : RtState) (d' : DataMem) : Prop :=
  match ProverAsm.Model.Shim.start c.hd c.ct o with
  | .error s => fieldOf d' c.res 0 = 2 ^ 64 - 1 ∧ fieldOf d' c.res 1 % 2 ^ 32 = s
  | .ok (program, _) => fieldOf d' c.res 0 ≠ 2 ^ 64 - 1 ∧ ∃ p' bl, HintPerm program p' ∧
    shimRepr.programAt d' c.res p' bl ∧
      SliceAt 48 8 shimRepr.witnessElem d' (fieldOf d' c.res 28) program.decoded.witness ∧
      fieldOf d' c.res 29 = program.decoded.witness.length ∧
      fieldOf d' c.res 29 ≤ fieldOf d' c.res 27 ∧ fieldOf d' c.res 27 < 2 ^ 63 ∧
      WitnessShape d' (fieldOf d' c.res 28) (fieldOf d' c.res 29) ∧
      fieldOf d' c.res 30 = c.outp.toNat ∧
      (∀ j < 6, fieldOf d' c.res (31 + j) = (publicInputWords c.x.input).getD j 0) ∧
      Owned c.σ₀ c.m0 σ' (bl ++ wBlocks d' (fieldOf d' c.res 28) (fieldOf d' c.res 29)
        (fieldOf d' c.res 27))

section
variable [Host] {c : SC}

/-- **`StartPost`** from the input and what the slot holds. -/
theorem startPost_of (h : SHyp c) {o : List Bool} {σ' : RtState} {d' : DataMem}
    (hr : StartRes c o σ' d') : StartPost shimRepr c.x c.outp c.res c.σ₀ c.m0 σ' d' := by
  obtain ⟨henc, -, hI, hH, hA, hNB, hNL, hS, hE, hV⟩ := h.input
  exact ⟨c.A, c.pI, c.pH, c.pA, c.pNB, c.pNL, c.pS, c.pE, c.pV, o, henc, h.pre.2.2.1.2.2.1,
    ProverAsm.Model.Shim.AreaOk.of_wordArea hI, ProverAsm.Model.Shim.AreaOk.of_wordArea hH,
    ProverAsm.Model.Shim.AreaOk.of_wordArea hA, ProverAsm.Model.Shim.AreaOk.of_byteArea hNB,
    ProverAsm.Model.Shim.AreaOk.of_wordArea hNL, ProverAsm.Model.Shim.AreaOk.of_wordArea hS,
    ProverAsm.Model.Shim.AreaOk.of_wordArea hE, ProverAsm.Model.Shim.AreaOk.of_wordArea hV, hr⟩

/-! ## The frame's geometry -/

theorem SHyp.rsp (h : SHyp c) : c.S + fsz ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨h.pre.1.1.1, h.pre.1.1.2.1⟩

theorem SC.base_toNat (h : SHyp c) : c.base.toNat = (rspOf c.m0).toNat - fsz := by
  have := h.rsp
  unfold SC.base
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- Region `0` of a cut past phase A is the frame at its base. -/
theorem base0 {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).regions[0]? = some (c.base, fsz + 8) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, hA0]
  simp only [Option.map_some]
  rw [hfx.base_eq]
  rfl

omit [Host] in
/-- Region `1` of a cut past phase A is `res`. -/
theorem base1 {A : Cut2} (hA1 : A.rs[1]? = some (Reg64.rdi.idx, 296)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).regions[1]? = some (c.res, 296) := by
  show (A.regions g)[1]? = _
  rw [Cut.regions_get, hA1]
  simp only [Option.map_some]
  rw [hfx.regs .rdi]
  rfl

omit [Host] in
/-- Region `3` of a cut past phase A is the output's struct. -/
theorem base3 {A : Cut2} (hA3 : A.rs[3]? = some (Reg64.rdx.idx, 32)) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) (d : MachineData) (ret : BitVec 64) :
    (A.env g d ret).regions[3]? = some (c.outp, 32) := by
  show (A.regions g)[3]? = _
  rw [Cut.regions_get, hA3]
  simp only [Option.map_some]
  rw [hfx.regs .rdx]
  rfl

theorem rs_get {A : Cut2} (hrs : A.rs.take 6 = baseRs) {j : Nat} (hj : j < 6) :
    A.rs[j]? = baseRs[j]? := by
  rw [← List.getElem?_take_of_lt hj, hrs]

/-- `start`'s writes: the slot and the output's `length` and `fault_pc`. -/
def W (c : SC) (p : BitVec 64) : Prop := InRange c.res 296 p ∨ InRange (at' c.outp 16) 16 p

/-- A byte the frame's base or the callees' stack holds is the call's scratch stack. -/
theorem scratch_of (h : SHyp c) {a : BitVec 64}
    (ha : InRange (c.base - BitVec.ofNat 64 c.S) (c.S + fsz) a) : scratch c.m0 (c.S + fsz) a := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hbs : (c.base - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - fsz - c.S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold scratch
  rw [inRange_iff (by omega), hbs] at ha
  rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

/-- A dirty byte of a cut past phase A: the call's scratch stack or its writes. -/
theorem dirty0_final (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {a : BitVec 64}
    (ha : InLim (A.env g d ret) dirty0 a) : scratch c.m0 (c.S + fsz) a ∨ W c a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have := h.rsp
  have hbt := SC.base_toNat h
  have hnwR : NoWrap c.res 296 := (h.pre.2.2.2.2.1 (c.res, 296) List.mem_cons_self).2.1
  have hnwO : NoWrap c.outp 32 := (h.pre.2.2.2.2.1 (c.outp, 32)
    (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  simp only [dirty0, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [base0 (rs_get hrs (by decide)) hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    refine .inl (scratch_of h ?_)
    have hbs : (c.base - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [inRange_iff (by omega), hbs]
    simp only at h1 h2
    omega
  · rw [base1 (rs_get hrs (by decide)) hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    unfold NoWrap at hnwR
    simp only at h1 h2
    exact .inr (.inl (by rw [inRange_iff hnwR]; omega))
  · rw [base3 (rs_get hrs (by decide)) hfx, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    unfold NoWrap at hnwO
    simp only at h1 h2
    refine .inr (.inr ?_)
    rw [inRange_iff (by rw [at', toNat_add_ofNat _ _ (by omega)]; omega), at',
      toNat_add_ofNat _ _ (by omega)]
    omega

/-- A byte of the outer memory: the runtime's at the entry or the call's scratch stack. -/
theorem out_final (h : SHyp c) {a : BitVec 64} (ha : c.Out a) :
    c.σ₀.own a ∨ scratch c.m0 (c.S + fsz) a := by
  rcases ha with ha | ha
  · exact .inl ha
  · refine .inr (scratch_of h ?_)
    have := h.rsp
    have hbt := SC.base_toNat h
    have hbs : (c.base - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    unfold SC.Below at ha
    rw [inRange_iff (by omega), hbs] at ha
    rw [inRange_iff (by omega), hbs]
    omega

/-! ## The return -/

/-- **The return**: a `ret` leaf of a cut `A` past phase A, writing at most `res`, is the run's
end, given the runtime's state `σ'` at the return and `StartPost` for it. -/
theorem exit_final (h : SHyp c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtS c A P g st)
    (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0) (hw : ∀ w ∈ outW, w ∈ A.words)
    (hdf : st.data.df = false) {S : SState} {a : Sym}
    (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt c.k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk fsz A.toCut S a lim = true)
    (hlim : ∀ q ∈ lim, q.1 = 1 ∧ q.2.2 ≤ 296) {σ' : RtState}
    (hn : RtNow c.rc σ' st'.data.dmem)
    (hpost : StartPost shimRepr c.x c.outp c.res c.σ₀ c.m0 σ' st'.data.dmem) : Final c st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hfx := hA.fixed
  have := h.rsp
  have hnwR : NoWrap c.res 296 := (h.pre.2.2.2.2.1 (c.res, 296) List.mem_cons_self).2.1
  have hnwO : NoWrap c.outp 32 := (h.pre.2.2.2.2.1 (c.outp, 32)
    (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  have hap : Apart c.res 296 c.outp 32 := h.pre.2.2.2.2.2.1
  -- The leaf's writes lie in `res`.
  have hlimR : ∀ p, InLim (A.envAt c.k g st.data) lim p → InRange c.res 296 p := by
    rintro p ⟨q, hq, b, sz, hb, hp1, hp2⟩
    obtain ⟨hq1, hq2⟩ := hlim q hq
    have hb1 : (A.envAt c.k g st.data).regions[1]? = some (c.res, 296) :=
      base1 (rs_get hrs (by decide)) hfx st.data _
    rw [hq1, hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    unfold NoWrap at hnwR
    rw [inRange_iff hnwR]
    omega
  have hwl : writesWithin S lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hsame : ∀ p, ¬ InRange c.res 296 p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ (hm.sameOutside_within hA.wf hwl) p fun h' ↦ hp (hlimR p h')
  have hb3 : (A.envAt c.k g st.data).base 3 = c.outp :=
    Env.base_eq (base3 (rs_get hrs (by decide)) hfx st.data _)
  -- The output's zeroed words, kept by the leaf.
  have hzero : ∀ o ∈ [16, 24], ∀ i < 8, st'.data.dmem.get? (c.outp + BitVec.ofNat 64 (o + i)) =
      some (byteOf (BitVec.ofNat 64 0) i) := by
    intro o ho i hi
    have hk := hA.m.known ⟨3, o, 8, .lit 0⟩
      (hw _ (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
                rcases ho with rfl | rfl <;> simp [outW])) i hi
    rw [hb3] at hk
    rw [hsame _ ?_]
    · exact hk
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      have hlt : o + i < 32 := by rcases ho with rfl | rfl <;> omega
      exact not_inRange_of_apart (Or.symm hap) hnwO hnwR hlt
  have hout : OutputWritten st'.data.dmem c.outp 0 0 := by
    refine ⟨natAt_of_bytes (Nat.two_pow_pos 64) fun i hi ↦ ?_,
      natAt_of_bytes (Nat.two_pow_pos 64) fun i hi ↦ ?_⟩
    · rw [at', ProverAsm.Model.End.Repr.addr_add]
      exact hzero 16 (by simp) i hi
    · rw [at', ProverAsm.Model.End.Repr.addr_add]
      exact hzero 24 (by simp) i hi
  have hown : ∀ p, σ'.own p → c.σ₀.own p ∨ (c.m0.dmem.get? p).isNone := fun p hp ↦
    hn.2.2.2 p hp
  refine .inl ⟨h1, h2, σ', ⟨⟨h3, hn.1, hn.2.1, ?_, fun p hp ↦ (hown p hp).elim .inl (.inr ∘ .inl),
    hn.2.2.1⟩, hown⟩, (hm.df.trans hdf), hout, hpost⟩
  refine h4.mono fun q hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · rcases inLim_append.mp hq with hq | hq
    · rw [hdirty] at hq
      rcases dirty0_final h hrs hfx hq with hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inl (.inl (hlimR q hq))))
  · exact hq.elim
  · rcases out_final h hq with hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
  · exact .inr (.inr (.inr hq))

end

end

end ProverX64V3Clmul.Shim.Start
