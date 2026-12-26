module

public import ProverAsm.Witness.X64.Tramp.Run.PadPiece
public import ProverAsm.Witness.X64.Tramp.Run.Stops

/-!
# `run`'s trampoline: facts every step from the head on uses

- `Ok.scratchOf`: a byte between the claim's stack's bottom and the entry's RSP is on the scratch
  stack;
- `Ok.limFrame`, `Ok.dirtyScratch`: the frame's region and the cuts' dirty ranges are on it;
- `stop_leaf`: a leaf of a walk at one of the stop entries' calls (`stopSites`), RSP the frame,
  reaches the stop entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte between the claim's stack's bottom and the entry's RSP is on the scratch stack. -/
theorem Ok.scratchOf (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat) : scratch x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratch, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
  omega

/-- Region `4` of a cut from the head on, the frame's region. -/
theorem region4 {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64} {d : MachineData}
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[4]? = some (b, sz)) :
    b = g 20 ∧ sz = 1320 := by
  have : (c.regions g)[4]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs] at this
  simp only [rs9, rs6, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-- Region `0` of a cut from the head on, the entry frame. -/
theorem region0 {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64} {d : MachineData}
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[0]? = some (b, sz)) :
    b = g 17 ∧ sz = 56 := by
  have : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs] at this
  simp only [rs9, rs6, List.cons_append, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-- **The frame's region is on the claim's stack.** -/
theorem Ok.limFrame (hx : Ok x) {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64}
    {d : MachineData} (h20 : g 20 = x.fr - 8#64) {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(4, 0, 1320)] a) : scratchRet x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  obtain ⟨rfl, rfl⟩ := region4 hrs hb
  exact hx.frameIn h20 (lo := 0) (hi := 1320) (by decide) h1 h2

/-- **The dirty ranges of a cut from the head on are on the scratch stack**: the pushes and the
frame's region. -/
theorem Ok.dirtyScratch (hx : Ok x) {c : Cut2} (hrs : c.rs = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1320)]) {g : Nat → BitVec 64} {d : MachineData}
    (h17 : g 17 = x.rsp0 - 48#64) (h20 : g 20 = x.fr - 8#64) {a : BitVec 64}
    (h : InLim (c.envAt k g d) c.dirty a) : scratch x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  have hbig := hx.big
  unfold StackOk at hst
  rw [hd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := region0 hrs hb
    rw [h17] at h1 h2
    have e : (x.rsp0 - 48#64).toNat = x.rsp0.toNat - 48 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
    rw [e] at h1 h2
    exact hx.scratchOf (by simp only at h1; omega) (by simp only at h2; omega)
  · obtain ⟨rfl, rfl⟩ := region4 hrs hb
    rw [h20] at h1 h2
    have e : (x.fr - 8#64).toNat = x.fr.toNat - 8 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e] at h1 h2
    exact hx.scratchOf (by simp only at h1; omega) (by simp only at h2; omega)

/-- `g 17` at a cut: the pushes' address. -/
theorem g17_of {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) : g 17 = x.rsp0 - 48#64 := by
  have := hA.fixed.base
  simp only [Ctx.rsp0] at *
  rw [← this]; exact (BitVec.add_sub_cancel _ _).symm

/-- **A call of a stop entry, reached by a walk from a cut**: the leaf at one of `stopSites` with
RSP the frame reaches the stop entry. -/
theorem stop_leaf (hp : Placed code k) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs9) {S : SState}
    (hm : Match (c.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 4 8))
    {i : Nat} (hi : i ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hb : (c.envAt k g st.data).regions[4]? = some (g 20, 1320) := by
    show (c.regions g)[4]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hr : rspOf st'.data = g 20 + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (c.envAt k g st.data).base 4 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (env := c.envAt k g st.data) hb]; rfl
  have hnw := hA.wf.noWrap 4 _ _ hb
  have hk := hm.kept_ro hA.wf
  obtain ⟨d, pc⟩ := st'
  simp only at hpc hr
  subst hpc
  refine stop_at hp hi (fun j hj ↦ ?_) ?_
  · rw [hr, BitVec.add_sub_cancel]
    exact hk _ (hA.wf.mapped 4 _ _ hb j (by omega))
  · rw [hr, BitVec.add_sub_cancel]
    unfold NoWrap; omega

end

end

end ProverAsm.Witness.X64.Tramp.Run
