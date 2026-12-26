module

public import ProverX64V3Clmul.Pool.Leaves.Head
public import ProverX64V3Clmul.Pool.Leaves.Arith
public import ProverX64V3Clmul.Pool.Leaves.Stops

/-!
# `build_leaves`' trampoline: an edge between cuts, in general

`Ok.edge`: `At2.next` for an edge between two cuts whose first region is the frame and whose dirty
range is the frame's `[0, fsz)`, the leaf writing only the frame. `Ok.leaf`: what a leaf that
writes only the frame keeps (the runtime, the output, the inputs, so what the job reads).

The values of the executor's tests (`ult_eval`, `eq_eval`) and loads (`load_usize`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

public section

/-- A ghost `σ` does not give. -/
theorem gOf_var [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none, Sym.eval]

/-- A ghost `σ` gives. -/
theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {e : Sym}
    (h : σ.lookup j = some e) : gOf σ env j = e.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

theorem base_of [Host] {c : Cut2} {k r j n : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : c.rs[r]? = some (j, n)) : (c.envAt k g d).base r = g j := by
  show ((c.regions g)[r]?.map (·.1)).getD 0 = g j
  rw [Cut.regions_get, h]; rfl

theorem regions_of [Host] {c : Cut2} {k r j n : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : c.rs[r]? = some (j, n)) : (c.envAt k g d).regions[r]? = some (g j, n) := by
  show (c.regions g)[r]? = _
  rw [Cut.regions_get, h]; rfl

theorem lookup_none_of {σ : List (Nat × Sym)} {j : Nat} (h : j ∉ σ.map Prod.fst) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, b⟩ := q
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup]
    rw [show (j == a) = false from beq_eq_false_iff_ne.mpr h.1]
    exact ih h.2

theorem ult_eval (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem eq_eval (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b <;> simp [h]

theorem ofNat_toNat' (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {k : Nat} {x : Ctx}

/-- **An edge between frame cuts.** -/
theorem frameEdge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own))
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ fsz)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : edgeOk2 σ A B p S limF = true)
    (hB0 : B.rs[0]? = some (17, fsz + 8)) (hBd : B.dirty = [(0, 0, fsz)])
    (hfr : Fresh2 x.m0 st'.data x.Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out NoH B P' (gOf σ (A.envAt k g st.data)) st' (rtRel x.σ0.own) := by
  have hσ : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1
  have h17 : gOf σ (A.envAt k g st.data) 17 = g 17 := by
    simp only [gOf, fixed_sv hσ (by decide : 17 < 18)]; rfl
  refine hA.next hm hpc hok hfr hal hbd (fun a h ↦ ?_) hP
  rcases h with h | h
  · exact .inl <| cov_frame hA0 hB0 hBd h17 (fun q hq ↦ by
      rcases List.mem_append.mp hq with hq | hq
      · exact hAd q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) h
  · exact h.elim

/-- **What a leaf writing only the frame keeps**: the runtime, the output's bytes, the inputs. -/
theorem Ok.leaf (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c P g st (rtRel x.σ0.own))
    (hd : c.dirty = [(0, 0, fsz)] ∨ c.dirty = []) (hr0 : c.rs[0]? = some (17, fsz + 8))
    {S : SState} {d' : MachineData} (hm : Match (c.envAt k g st.data) S d')
    (hw : writesWithin S limF = true) :
    SameOutside st.data.dmem d'.dmem (scratchRet x.m0 x.S) ∧ Kept st.data.dmem d'.dmem ∧
      (∀ p, x.y.inputs p → d'.dmem.get? p = x.m0.dmem.get? p) ∧ x.y.ReadsAt d'.dmem := by
  obtain ⟨hs, hk⟩ := hx.frameWrites hA hr0 hm hw
  have hin : ∀ p, x.y.inputs p → d'.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦ by
    rw [hs p fun h ↦ (hx.inputOff hp).2.1 h]
    refine hA.frame p fun h ↦ ?_
    rcases h with h | h | h | h
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rcases hd with hd | hd <;> rw [hd] at hq
      · simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨rfl, rfl⟩ := region0 hr0 hb
        have h17 : g 17 = x.fb := by
          have := hA.fixed.base
          simp only [Ctx.fb, Ctx.rsp0]
          rw [← this, BitVec.add_sub_cancel]
        rw [h17] at h1 h2
        exact (hx.inputOff hp).2.1 (hx.frameRet (by simp only at h1; omega) (by simp only at h2; omega))
      · cases hq
    · exact h
    · exact hx.inputNotOut hp h
    · have := (hx.inputOff hp).1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  exact ⟨hs, hk, hin, hx.reads hin⟩

/-- **A leaf at a panic's block**, RSP the frame's word `8`: the machine reaches the stop entry. -/
theorem Ok.stopLeaf (hp : Placed code k) (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) (hr0 : c.rs[0]? = some (17, fsz + 8)) {S : SState}
    (hm : Match (c.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) {i : Nat}
    (hi : i ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + i)) : Eventually (step1 Host.exe) AtStop st' := by
  have h17 : g 17 = x.fb := by
    have := hA.fixed.base
    simp only [Ctx.fb, Ctx.rsp0]
    rw [← this, BitVec.add_sub_cancel]
  have hr : rspOf st'.data = x.fb + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [base_of hr0, h17]; rfl
  have hk : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  have hf : fsz = 64752 := rfl
  obtain ⟨d, pc⟩ := st'
  simp only at hpc hr
  subst hpc
  refine stop_at hp hi (fun j hj ↦ ?_) ?_
  · rw [hr, BitVec.add_sub_cancel]
    exact hx.stackKept hk (hx.frameByte (by omega : j < fsz + 8)).2
  · rw [hr, BitVec.add_sub_cancel]
    unfold NoWrap; omega

end

end

end ProverX64V3Clmul.Pool.Leaves
