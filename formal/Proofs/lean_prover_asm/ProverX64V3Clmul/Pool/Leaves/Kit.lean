module

public import ProverX64V3Clmul.Pool.Leaves.Facts
public import ProverX64V3Clmul.Pool.Leaves.State
public import ProverAsm.Bus.X64.Kit
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `build_leaves`' trampoline: what every step uses

- the claim's stack: the frame (`Ok.frameRet`) and the outer stack below it (`Ok.lowRet`) are on
  it;
- `Ok.inputsAt`: at every cut, the input bytes are the entry's (no step writes them), so
  `ReadsAt` holds there (`Ok.readsAt`);
- `load_usize`: a symbolic load of a `usize` the job reads;
- `cov0`: the frame's dirty range carries over an edge between cuts whose only dirty range is the
  frame.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.rsp_toNat (hx : Ok x) : x.S ≤ x.rsp0.toNat ∧ x.rsp0.toNat + 8 ≤ 2 ^ 64 :=
  ⟨hx.stack.1, hx.stack.2.1⟩

theorem Ok.fb_toNat (hx : Ok x) : x.fb.toNat = x.rsp0.toNat - fsz := by
  have := hx.rsp_toNat
  have := hx.big
  simp only [Ctx.fb]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

theorem Ok.lo_toNat (hx : Ok x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.rsp_toNat
  simp only [Ctx.lo]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have : x.S < 2 ^ 64 := by omega
  omega

/-- A byte between the claim's stack's bottom and the return address's end is on the claim's
stack. -/
theorem Ok.stackOf (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat + 8) : scratchRet x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have := hx.rsp_toNat
  unfold scratchRet InRange
  rw [show rspOf x.m0 - BitVec.ofNat 64 x.S = x.lo from rfl, BitVec.toNat_sub]
  omega

/-- **The frame's bytes are on the claim's stack.** -/
theorem Ok.frameRet (hx : Ok x) {a : BitVec 64} (h1 : x.fb.toNat ≤ a.toNat)
    (h2 : a.toNat < x.fb.toNat + (fsz + 8)) : scratchRet x.m0 x.S a := by
  have := hx.fb_toNat
  have := hx.lo_toNat
  have := hx.big
  have := hx.rsp_toNat
  exact hx.stackOf (by omega) (by omega)

/-- A byte between the claim's stack's bottom and RSP at the entry is on the scratch stack. -/
theorem Ok.scratchOf (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat) : scratch x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have := hx.rsp_toNat
  unfold scratch InRange
  rw [show rspOf x.m0 - BitVec.ofNat 64 x.S = x.lo from rfl, BitVec.toNat_sub]
  omega

/-- The outer stack is on the claim's stack. -/
theorem Ok.lowRet (hx : Ok x) {a : BitVec 64} (h : InRange x.lo (x.fb - x.lo).toNat a) :
    scratchRet x.m0 x.S a := by
  have hfb := hx.fb_toNat
  have hlo := hx.lo_toNat
  have := hx.big
  have := hx.rsp_toNat
  have e : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  rw [e] at h
  have h' := (inRange_iff (x := x.lo) (a := a) (n := x.fb.toNat - x.lo.toNat) (by omega)).mp h
  exact hx.stackOf h'.1 (by omega)

/-- An input byte is no outer byte. -/
theorem Ok.inputNotOut (hx : Ok x) {p : BitVec 64} (hp : x.y.inputs p) : ¬ x.Out p := by
  obtain ⟨-, hs, hoff, hout⟩ := hx.inputOff hp
  rintro (h | h | h)
  · exact hs (hx.lowRet h)
  · exact hoff.1 h
  · exact hout h

/-- **The input bytes are the entry's at every cut**: no step writes them, outside the frame, the
outer memory and the unmapped bytes. -/
theorem Ok.inputsAt [Host] {k : Nat} (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own))
    (hd : c.dirty = [(0, 0, fsz)]) (hr0 : c.rs[0]? = some (17, fsz + 8)) (hH : ∀ a, ¬ H g a) :
    ∀ p, x.y.inputs p → st.data.dmem.get? p = x.m0.dmem.get? p := by
  intro p hp
  have h17 : g 17 = x.fb := by
    have := hA.fixed.base
    simp only [Ctx.fb, Ctx.rsp0]
    rw [← this, BitVec.add_sub_cancel]
  obtain ⟨hmap, hs, -, -⟩ := hx.inputOff hp
  refine hA.frame p fun h ↦ ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [hd, List.mem_singleton] at hq
    subst hq
    have : (c.regions g)[0]? = some (b, sz) := hb
    rw [Cut.regions_get, hr0] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [h17] at h1 h2
    exact hs (hx.frameRet (by simp only at h1; omega) (by simp only at h2; omega))
  · exact hH _ h
  · exact hx.inputNotOut hp h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **What the job reads holds at every cut.** -/
theorem Ok.readsAt [Host] {k : Nat} (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own))
    (hd : c.dirty = [(0, 0, fsz)]) (hr0 : c.rs[0]? = some (17, fsz + 8)) (hH : ∀ a, ¬ H g a) :
    x.y.ReadsAt st.data.dmem :=
  hx.reads (hx.inputsAt hA hd hr0 hH)

end

/-! ## Loads -/

/-- A `usize` is a word of 8 bytes. -/
theorem wordAt_of_usize {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : WordAt d a 8 n :=
  wordAt_of_digits (by have := h.1; simpa using this) fun i hi ↦ by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
    simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

/-- **A symbolic load of a `usize`.** -/
theorem load_usize [Kraken.Labels] {env : Env} {r o v : Nat}
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) v) :
    (Sym.load r o 8).eval env = BitVec.ofNat 64 v :=
  ProverAsm.Runtime.LibcWitness.load_of_wordAt (wordAt_of_usize h)

/-! ## The frame's dirty range -/

/-- **The frame's dirty range carries over** an edge between cuts whose dirty ranges are the
frame's, region `0` kept. -/
theorem cov0 [Kraken.Labels] {A B : Cut2} {envA envB : Env} (hA : A.dirty = [(0, 0, fsz)])
    (hB : B.dirty = [(0, 0, fsz)]) (h0 : envA.regions[0]? = envB.regions[0]?) {a : BitVec 64}
    (h : InLim envA (A.dirty ++ [(0, 0, fsz)]) a) : InLim envB B.dirty a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [hA] at hq
  have hq0 : q = (0, 0, fsz) := by simpa using hq
  subst hq0
  rw [hB]
  exact ⟨(0, 0, fsz), List.mem_singleton_self _, b, sz, h0 ▸ hb, h1, h2⟩

end

end ProverX64V3Clmul.Pool.Leaves
