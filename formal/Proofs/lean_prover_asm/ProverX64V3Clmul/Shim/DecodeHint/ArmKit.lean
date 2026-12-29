module

public import ProverX64V3Clmul.Shim.DecodeHint.Chk

/-!
# `decode_hint`'s arms: what their proofs share

At an arm's block (`arm i`) nothing is allocated yet (`ArmP`): the runtime at the entry's `σ0`.
An arm's walk ends in error returns (`arm_err`: `BAD_INPUT` at `out`, `armPart` failing) and in
`chk` (`arm_chk`: the hint in registers, `armPart` giving it with no block). A leaf's conditions
are about the record's words (`toNat_rec`); `cond_simp` turns them into facts about `w m0`, and
`part_simp` runs `armPart` on those facts.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq WrIn)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverX64V3Clmul.Shim.StartK (DecodeHintPost)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes badInput)

set_option Elab.async false

@[expose] public section

/-- **At an arm's block**: DF clear, the runtime at the entry's `σ0` and the hole as there. -/
def ArmP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (_ : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ RtH rt σ0 m0 σ0 d

end

public section

/-! ## Facts of the conditions -/

theorem div32 {x : Nat} : x / 2 ^ 32 = 0 ↔ x < 2 ^ 32 := by omega

theorem eval_and_self [Kraken.Labels] (env : Env) (a : Sym) :
    ((Sym.bin .and .W64 a a).eval env).toNat = (a.eval env).toNat := by
  show (BinOp.apply .and .W64 (a.eval env) (a.eval env)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem bitsDest_eq0 {kind off : Nat} (hk : kind = 0) (h : off < 2 ^ 32) :
    ProverAsm.Model.Shim.bitsDest kind off = pure (.stack off) := by
  subst hk; exact bitsDest_stack h

theorem bitsDest_eq1 {kind off : Nat} (hk : kind = 1) (h : off < 2 ^ 32) :
    ProverAsm.Model.Shim.bitsDest kind off = pure (.heap off) := by
  subst hk; exact bitsDest_heap h

theorem kOf_lane {a : Nat} (ha : a < 2 ^ 64) : (ProverAsm.Model.Shim.kOf a).lane.toNat = a := by
  simp [ProverAsm.Model.Shim.kOf]
  omega

theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp only [h, ↓reduceIte]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp only [h, ↓reduceIte]

/-- A leaf's conditions as facts of the record's words (`hR` the loads). -/
macro "cond_simp" hR:ident hc:ident : tactic => `(tactic| (
  simp (disch := decide) only [CondsOk, AllOf, DecodeOp.eval_not, DecodeOp.eval_and,
    DecodeOp.eval_eq0, DecodeOp.eval_eqn, DecodeOp.eval_ult, DecodeOp.toNat_shr32, DecodeOp.eval_or,
    eval_and_self, $hR:ident, DecodeOp.or_shr_zero, div32, DecodeOp.or_lt_iff, Nat.succ_le_iff, Nat.reduceDiv, Bool.not_eq_true',
    Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, and_true]
    at $hc:ident))

/-- `armPart` of the record's words, the kind `hK`, on the facts in context. -/
macro "part_simp" hK:ident : tactic => `(tactic| (
  simp (disch := omega) only [armPart, getD_recOf, $hK:ident, u32Of_pos, u32Of_neg, bitsDest_eq0,
    bitsDest_eq1, bitsDest_off, bitsDest_kind, pure_bind, fail_bind, ite_t, ite_f, Nat.reduceAdd]))

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {c : Cut2} {ex : List (BitVec 64 × Nat)}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-! ## `arm`'s bytes -/

/-- **An `arm` byte at a cut is the entry's**, the cut's heap part not data memory at the entry. -/
theorem arm_kept (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex) (hd : c.dirty = [(0, 0, frameSize)])
    (hH : ∀ a, H g a → Unm m0 a) {i : Nat} (hi : i < 16) :
    st.data.dmem.get? (reg m0 .r8 + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .r8 + BitVec.ofNat 64 i) := by
  have hx : (reg m0 .r8, 16) ∈ regs8 m0 := by simp [regs8, frameRs, objAddrs]
  obtain ⟨hnw, hent⟩ := regs8_ent hpre hS _ hx
  have he := hent i hi
  have hap : Apart (rspOf m0 - BitVec.ofNat 64 frameSize) (frameSize + 8) (reg m0 .r8) 16 := by
    have := (Callees.frame_facts hpre.1 (Callees.oldOk_nil _ _ _) hS).2
    simp only [frameRs, objAddrs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
    exact this.1.2
  have hunm : ¬ Unm m0 (reg m0 .r8 + BitVec.ofNat 64 i) := fun hq ↦ by
    have h1 := he.1
    unfold Unm at hq
    rw [Option.isNone_iff_eq_none.mp hq] at h1
    cases h1
  refine hA.frame _ fun hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hq
    rw [hd, List.mem_singleton] at hq
    subst hq
    rw [hreg] at hb
    simp only [regs8, frameRs, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    unfold Apart at hap
    unfold NoWrap at hnw
    simp only at h1 h2 hap hnw
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  · exact hunm (hH _ hq)
  · exact he.2 hq
  · exact hunm hq

/-- **The sizes' slice at the entry**: none used. -/
theorem armAt_entry (hpre : DecodeHintPre rt S σ0 names arms m0) {d : DataMem}
    (he : Agree m0.dmem d (reg m0 .r8) 16) : ArmAt m0 arms arms d := by
  refine ArmAt.congr ⟨hpre.2.2.2.1, ?_⟩ he
  rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  exact (Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)).symm

/-! ## An arm's leaves -/

/-- **An error return**: `BAD_INPUT` at `out`, `armPart` failing. -/
theorem arm_err (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut Sy (.var 16) [(1, 0, 8)] = true)
    (hL : (c.dirty ++ [(1, 0, 8)]).all (okq frameSize objs [1]) = true)
    (hL' : (c.dirty ++ [(1, 0, 8)]).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (hbad : ∀ i < 8, findWrite 1 i Sy.mem = some (.lit 8589934591, i))
    (hfail : armPart (recOf (w m0)) names arms = ProverAsm.Model.Shim.fail badInput) :
    Done rt S σ0 names arms m0 st' :=
  err_done hpre hS hA hreg hm hpc hok hL hL' hA.p.1 hA.p.2
    (bad_out hm (by rw [hreg]; rfl) hbad) (consumes_armPart_fail hfail)

/-- **An arm's leaf at `chk`** under `σ`: the hint `h` in the registers, of no block, `armPart`
giving it with `used` words. -/
theorem arm_chk (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex) (hd : c.dirty = [(0, 0, frameSize)])
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + chk.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ c chk 8 Sy [] = true)
    (hcv : (c.dirty ++ []).all (covered σ [] c chk) = true) (hwl : writesWithin Sy [] = true)
    {h : ProverAsm.Model.Execute.RHint} {used : Nat}
    (hpart : armPart (recOf (w m0)) names arms = pure (h, used, arms))
    (h26 : (gOf σ (c.envAt k g st.data) 28).toNat = 8 * (2 + used)) (hu : 2 + used < 11)
    (h27 : (gOf σ (c.envAt k g st.data) 29).toNat < 16)
    (h22 : (gOf σ (c.envAt k g st.data) 24).toNat < 2 ^ 32)
    (hh : ∀ d, HintAt (fldsOf (gOf σ (c.envAt k g st.data))) d h)
    (hnil : blkOf (fldsOf (gOf σ (c.envAt k g st.data))) = []) :
    At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0)
      (gOf σ (c.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hdf, hrt⟩ := hA.p
  have heq := same_nil hA hm hwl
  refine At2.next hA hm hpc hok (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    ?_ (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h.elim) ⟨(hm.df).trans hdf, σ0, [], h, used, arms,
      2 + used, leaf_rt hpre hS hA hreg hm hwl (by decide) hrt, fun _ h ↦ .inl h,
      by rw [hpart]; exact Consumes.pure _, h26, le_refl _, hu, fun i h1 h2 ↦ absurd h2 (by omega),
      h27, h22, hh _, ⟨by rw [hnil]; rfl, by rw [hnil]; intro b hb; cases hb⟩,
      armAt_entry hpre fun i hi ↦ by
        rw [heq, arm_kept hpre hS hA hreg hd (fun _ h ↦ h.elim) hi]⟩
  intro q hq
  simp only [chk, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (gOf σ (c.envAt k g st.data) 28).toNat < 81
    omega
  · exact h27
  · show ((Sym.un .trunc .W32 (.var 29)).eval (chk.envAt k _ st'.data)).toNat < 16
    rw [DecodeOp.toNat_trunc32]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h27

/-- **An arm's `ret` leaf that stores the hint** `h` (the words `f`, of no block), `armPart` giving
it with `used` words, those after it zero: `Done`. -/
theorem arm_ret (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex) (hd : c.dirty = [(0, 0, frameSize)])
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut Sy (.var 16) [(1, 0, 40)] = true)
    (hL : (c.dirty ++ [(1, 0, 40)]).all (okq frameSize objs [1, 2]) = true)
    (hL' : (c.dirty ++ [(1, 0, 40)]).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    {f : Flds} {h : ProverAsm.Model.Execute.RHint} {used : Nat}
    (hst : Stored st'.data.dmem (reg m0 .rdi) f) (hh : HintAt f st.data.dmem h) (hnil : blkOf f = [])
    (hpart : armPart (recOf (w m0)) names arms = pure (h, used, arms))
    (hz : Zero11 (w m0) (2 + used)) :
    Done rt S σ0 names arms m0 st' := by
  obtain ⟨hdf, hrt⟩ := hA.p
  have hdec : Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) []
      (.ok (h, arms)) := by
    have := consumes_armPart_ok (o := []) (x := (h, used, arms)) (by rw [hpart]; exact Consumes.pure _)
    dsimp only at this
    simpa only [hz, ite_true] using this
  exact ok_done hpre hS hA (fun _ h ↦ h.elim) hreg hm hpc hok hL hL' (by decide) hdf hrt (fun _ h ↦ .inl h) hst hh
    ⟨by rw [hnil]; rfl, by rw [hnil]; intro b hb; cases hb⟩
    (armAt_entry hpre fun i hi ↦ arm_kept hpre hS hA hreg hd (fun _ h ↦ h.elim) hi) hdec

end

end

end ProverX64V3Clmul.Shim.DecodeHint
