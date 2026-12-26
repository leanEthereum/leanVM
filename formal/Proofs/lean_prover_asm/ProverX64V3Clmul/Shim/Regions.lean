module

public import ProverX64V3Clmul.Shim.Exit

/-!
# `leanvm_prover_prove`: the regions of its cuts

The first six regions of every cut (the frame, the input, the output, the two GOT slots, the jump
table) hold bytes no callee claims (`Ctx.Held`: data memory at the entry, not the runtime's, not
the callees' stack): `held_base`. A callee's footprint (the runtime's memory, its stack, the blocks
it gives back, memory that was not data memory) misses them (`held_not_rc`).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement

@[expose] public section

/-- **Bytes no callee claims**: data memory at the entry, not the runtime's, not the callees'
stack. -/
def Ctx.Held (c : Ctx) (a : BitVec 64) : Prop :=
  (c.m0.dmem.get? a).isSome ∧ ¬ c.σ₀.own a ∧ ¬ c.Below a

section
variable [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop}

theorem Ctx.Held.not_fresh {a : BitVec 64} (h : c.Held a) : ¬ c.Fresh a := ProverX64V3Clmul.Shim.Ctx.not_fresh h.1 h.2.1

omit [Host] in
/-- Two offsets from two bases that do not wrap are the same address when their sums are. -/
theorem addr_eq {a b : BitVec 64} {i j : Nat} (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64)
    (h : a.toNat + i = b.toNat + j) : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j :=
  BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ ha, toNat_add_ofNat _ _ hb]; exact h)

theorem objs_stack : (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8) ∈ c.objs := by
  simp [Ctx.objs]

/-- The callees' stack's base. -/
theorem stack_toNat (he : EntryHyp c x R) :
    (c.base - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - frameSize - c.S := by
  have := he.rsp
  have hb := Ctx.base_toNat he
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of the stack, the callees' to the return address, is the `j`th from its base. -/
theorem stack_byte (he : EntryHyp c x R) {j : Nat} (hj : j < c.S + frameSize + 8) :
    (c.m0.dmem.get? (c.base - BitVec.ofNat 64 c.S + BitVec.ofNat 64 j)).isSome ∧
      ¬ c.σ₀.own (c.base - BitVec.ofNat 64 c.S + BitVec.ofNat 64 j) := by
  have := he.rsp
  have hs := stack_toNat he
  refine ⟨?_, he.notOwn _ objs_stack j hj⟩
  have hm := he.stack.2.2 j (by omega)
  have hlo : (rspOf c.m0 - BitVec.ofNat 64 (frameSize + c.S)).toNat =
      (rspOf c.m0).toNat - frameSize - c.S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rwa [addr_eq (by omega) (by omega) (show _ = (c.base - BitVec.ofNat 64 c.S).toNat + j by
    rw [hlo, hs])] at hm

/-- A frame byte is held. -/
theorem held_frame (he : EntryHyp c x R) {i : Nat} (hi : i < frameSize + 8) :
    c.Held (c.base + BitVec.ofNat 64 i) := by
  have := he.rsp
  have hb := Ctx.base_toNat he
  have hs := stack_toNat he
  have heq : c.base + BitVec.ofNat 64 i = c.base - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S + i) :=
    addr_eq (by omega) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := stack_byte he (j := c.S + i) (by omega)
  rw [← heq] at h1 h2
  refine ⟨h1, h2, fun hB ↦ ?_⟩
  unfold Ctx.Below at hB
  rw [inRange_iff (by omega), hs, toNat_add_ofNat _ _ (by omega), hb] at hB
  omega

/-- A byte of the callees' stack is the entry's, not the runtime's. -/
theorem below_held (he : EntryHyp c x R) {a : BitVec 64} (h : c.Below a) :
    (c.m0.dmem.get? a).isSome ∧ ¬ c.σ₀.own a := by
  have := he.rsp
  have hs := stack_toNat he
  unfold Ctx.Below at h
  obtain ⟨j, hj, rfl⟩ := inRange_exists (by unfold NoWrap; omega) h
  exact stack_byte he (by omega)

/-- A byte of the callees' stack is not fresh. -/
theorem below_not_fresh (he : EntryHyp c x R) {a : BitVec 64} (h : c.Below a) : ¬ c.Fresh a :=
  let ⟨h1, h2⟩ := below_held he h
  Ctx.not_fresh h1 h2

/-- A byte of an object of the entry's other than the stack is held. -/
theorem held_obj (he : EntryHyp c x R) {o : BitVec 64 × Nat} (ho : o ∈ c.objs.tail)
    (hmap : Mapped c.m0.dmem o.1 o.2) {i : Nat} (hi : i < o.2) : c.Held (o.1 + BitVec.ofNat 64 i) := by
  refine ⟨hmap i hi, he.notOwn o (List.mem_of_mem_tail ho) i hi, fun hB ↦ ?_⟩
  have hap : Apart (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) o.1 o.2 := by
    have hp := he.apart
    simp only [Ctx.objs, List.tail_cons] at ho hp
    exact (List.pairwise_cons.mp hp).1 o ho
  have hnw := he.noWrap o (List.mem_of_mem_tail ho)
  have := he.rsp
  have hs := stack_toNat he
  unfold Ctx.Below at hB
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by omega), hs, toNat_add_ofNat _ _ (by omega)] at hB
  omega

/-- The input's bytes are held. -/
theorem held_inp (he : EntryHyp c x R) {i : Nat} (hi : i < 192) :
    c.Held (c.inp + BitVec.ofNat 64 i) := by
  refine held_obj he (o := (c.inp, 192)) (by simp [Ctx.objs]) (fun j hj ↦ ?_) hi
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, hall⟩ := he.input.2.2.2
  have hw := hall.2.1
  have hlen := hw.2 (j / 8) (by simp [publicInputWords, limbWords]; simp only at hj; omega)
  have := hlen.2.1 (j % 8) (by simp [leBytes]; omega)
  rw [at', addr_add, show 8 * (j / 8) + j % 8 = j by omega] at this
  rw [this]
  rfl

/-- The output's bytes are held. -/
theorem held_outp (he : EntryHyp c x R) {i : Nat} (hi : i < 32) :
    c.Held (c.outp + BitVec.ofNat 64 i) := by
  refine held_obj he (o := (c.outp, 32)) (by simp [Ctx.objs]) (fun j hj ↦ ?_) hi
  obtain ⟨-, -, hw, hm, -⟩ := he.output
  by_cases h : j < 16
  · have := (hw.2 (j / 8) (by simp; omega)).2.1 (j % 8) (by simp [leBytes]; omega)
    rw [at', addr_add, show 8 * (j / 8) + j % 8 = j by omega] at this
    rw [this]
    rfl
  · have := hm (j - 16) (by simp only at hj; omega)
    rwa [at', addr_add, show 16 + (j - 16) = j by omega] at this

/-- The jump table's bytes are held. -/
theorem held_jt (he : EntryHyp c x R) {i : Nat} (hi : i < 20) :
    c.Held (c.jt + BitVec.ofNat 64 i) :=
  held_obj he (o := (c.jt, 20)) (by simp [Ctx.objs]) he.jt.1 hi

/-- A GOT slot's bytes are held. -/
theorem held_got (he : EntryHyp c x R) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    c.Held (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, ⟨hgs, -⟩, hoff⟩ := he.rt
  obtain ⟨⟨hm, -⟩, hnw, hno⟩ := hgs l hl
  refine ⟨hm i hi, hno i hi, fun hB ↦ ?_⟩
  have hg := he.gotApart _ objs_stack l hl i hi
  apply hg
  dsimp only
  have := he.rsp
  have hs := stack_toNat he
  unfold Ctx.Below at hB
  rw [inRange_iff (by omega), hs] at hB
  rw [inRange_iff (by omega), hs]
  omega

/-- **The first six regions of a cut hold held bytes**: the frame, the input, the output, the GOT
slots of `free` and `memcpy`, the jump table. -/
theorem held_base (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g st (rtRel c.σ₀.own)) {r : Nat} (hr : r < 6) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt c.k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    c.Held (b + BitVec.ofNat 64 i) := by
  have hrr : A.rs[r]? = baseRs[r]? := by rw [← hrs, List.getElem?_take_of_lt hr]
  have hreg : (A.envAt c.k g st.data).regions[r]? = (baseRs[r]?).map fun p ↦ (g p.1, p.2) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrr]
  have hlb : ∀ l j, labsIdx.lookup l = some j →
      (A.envAt c.k g st.data).base j = (Kraken.label! l).toBitVec := fun l j h ↦
    hA.m.labels l j (by show A.labels.lookup l = some j; rw [hlab]; exact h)
  rw [hreg] at hb
  have hbase : (A.envAt c.k g st.data).base r = b := by
    show (((A.envAt c.k g st.data).regions[r]?).map (·.1)).getD 0 = b
    rw [hreg, hb]
    rfl
  match r, hr, hb, hbase with
  | 0, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.base_eq]
    exact held_frame he hi
  | 1, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.regs .rdi]
    exact held_inp he hi
  | 2, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.regs .rsi]
    exact held_outp he hi
  | 3, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb "free@GOTPCREL" 3 rfl]
    exact held_got he (l := "free") (by decide) hi
  | 4, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb "memcpy@GOTPCREL" 4 rfl]
    exact held_got he (l := "memcpy") (by decide) hi
  | 5, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb ".LJTI32_0" 5 rfl]
    exact held_jt he hi

end

end

end ProverX64V3Clmul.Shim
