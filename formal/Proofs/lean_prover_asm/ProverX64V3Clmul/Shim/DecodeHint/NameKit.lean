module

public import ProverAsm.Runtime.X64.OutFrame
public import ProverAsm.Runtime.X64.RtCall
public import ProverX64V3Clmul.Shim.DecodeHint.ArmKit

/-!
# `decode_hint`'s reads outside its regions, and the `u32` status stores

The precondition lists the bytes `decode_hint` reads but never writes (`ListedR`): the record, the
sizes, the jump tables, the names' slice and each name's bytes, the pool. Each such byte, data
memory at the entry, is the entry's at every cut (`listed_kept`), and a range inside one is not the
outer memory nor in the frame or the objects (`listed_apart`). The name arms and `AllocArm`'s
error returns store the status as two `u32` (`status_u32`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt namesRegions)
open ProverX64V3Clmul.Shim (decodeHintPools)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat)

set_option Elab.async false

@[expose] public section

/-- **The regions `decode_hint` reads and does not write**, as its precondition lists them. -/
def ListedR [Kraken.Labels] (names : List String) (arms : List Nat) (m0 : MachineData) :
    List (BitVec 64 × Nat) :=
  (reg m0 .rsi, 88) :: (BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .r8) 0), 8 * arms.length) ::
    ((Kraken.label! ".LJTI18_0").toBitVec, 64) :: ((Kraken.label! ".LJTI18_1").toBitVec, 64) ::
    namesRegions m0.dmem (reg m0 .rdx) names.length ++
    ProverAsm.Statement.tableRegions decodeHintPools

end

public section

/-! ## The `u32` status -/

/-- **The status as two `u32`**: the tag all ones at `0`, the status `s` the low `u32` of `v` at
`4`. -/
theorem status_u32 [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 40))
    (h0 : ∀ i < 4, findWrite 1 (0 + i) Sy.mem = some (.lit 4294967295, 0 + i)) {v : Sym}
    (h4 : ∀ i < 4, findWrite 1 (4 + i) Sy.mem = some (v, 0 + i)) {s : Nat}
    (hv : (v.eval env).toNat % 2 ^ 32 = s) : StatusRHintAt d.dmem b (.error s) := by
  refine ⟨?_, ?_⟩
  · rw [u32_out hm hr (o := 0) (s := 0) (by decide) h0]
    show (BitVec.ofNat 64 4294967295).toNat / 1 % 2 ^ 32 = 2 ^ 32 - 1
    rw [BitVec.toNat_ofNat]
    rfl
  · rw [u32_out hm hr (o := 4) (s := 0) (by decide) h4]
    simpa only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] using hv

/-! ## The listed reads -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {c : Cut2} {ex : List (BitVec 64 × Nat)}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- A byte of the frame (with the return address) is on the stack. -/
theorem frame_scr (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0 - BitVec.ofNat 64 frameSize).toNat ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0 - BitVec.ofNat 64 frameSize).toNat + (frameSize + 8)) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  rw [rsp_sub (by omega)] at h1 h2
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit [Host] in
/-- A byte of the outer memory that is not the runtime's is on the stack. -/
theorem out_scr {a : BitVec 64}
    (h : OutD σ0 S m0 a) (hown : ¬ σ0.own a) : scratchRet m0 S a := by
  rcases h with h | h | ⟨_, hr, _⟩
  · exact absurd h hown
  · unfold InRange at h
    unfold scratchRet InRange
    exact Nat.lt_of_lt_of_le h (by omega)
  · cases hr

/-- **A listed byte at a cut is the entry's**, data memory at the entry, the cut's heap part not
data memory at the entry. -/
theorem listed_kept (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hd : c.dirty.all (okq frameSize objs [1, 2]) = true)
    (hH : ∀ a, H g a → Unm m0 a) {x : BitVec 64 × Nat} (hx : x ∈ ListedR names arms m0)
    {i : Nat} (hi : i < x.2) (hmap : (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome) :
    st.data.dmem.get? (x.1 + BitVec.ofNat 64 i) = m0.dmem.get? (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hb⟩ := hpre.2.2.2.2.2.2.2.2.1 x hx
  obtain ⟨hown, hscr, hout, harm⟩ := hb i hi
  have hunm : ¬ Unm m0 (x.1 + BitVec.ofNat 64 i) := fun hq ↦ by
    unfold Unm at hq
    rw [Option.isNone_iff_eq_none.mp hq] at hmap
    cases hmap
  refine hA.frame _ fun hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · rcases dirty_byte hpre hS hreg hd hq with h | ⟨o, ho, hin⟩
    · exact hscr h
    · simp only [objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · exact hout hin
      · exact harm hin
  · exact hunm (hH _ hq)
  · exact hscr (out_scr hq hown)
  · exact hunm hq

/-- **A range inside a listed region** that does not wrap is apart from the frame and the
objects, and none of it is outer memory. -/
theorem listed_apart (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    {x : BitVec 64 × Nat} (hx : x ∈ ListedR names arms m0) {o n : Nat} (hon : o + n ≤ x.2)
    (hn : 0 < n) :
    NoWrap (x.1 + BitVec.ofNat 64 o) n ∧
      (∀ y ∈ frameRs frameSize objs m0, Apart (x.1 + BitVec.ofNat 64 o) n y.1 y.2) ∧
      ∀ i < n, ¬ OutD σ0 S m0 (x.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hb⟩ := hpre.2.2.2.2.2.2.2.2.1 x hx
  unfold NoWrap at hnw
  have hsub : ∀ i < n, x.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = x.1 + BitVec.ofNat 64 (o + i) :=
    fun i _ ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hnw' : NoWrap (x.1 + BitVec.ofNat 64 o) n := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  refine ⟨hnw', fun y hy ↦ ?_, fun i hi hout ↦ ?_⟩
  · have hnwy : NoWrap y.1 y.2 ∧ 0 < y.2 := by
      simp only [frameRs, objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl | rfl
      · refine ⟨?_, Nat.zero_lt_succ _⟩
        unfold NoWrap
        rw [rsp_sub (by omega)]
        omega
      · exact ⟨(hpre.1.2.2.1 (reg m0 .rdi, 40) (by simp [objAddrs])).2.1, Nat.zero_lt_succ _⟩
      · exact ⟨(hpre.1.2.2.1 (reg m0 .r8, 16) (by simp [objAddrs])).2.1, Nat.zero_lt_succ _⟩
    refine Callees.apart_of_disj hnwy.1 hn hnwy.2 fun i hi hin ↦ ?_
    rw [hsub i hi] at hin
    obtain ⟨-, hscr, hout, harm⟩ := hb (o + i) (by omega)
    simp only [frameRs, objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | rfl | rfl
    · rw [inRange_nat (by unfold NoWrap; rw [rsp_sub (by omega)]; omega)] at hin
      exact hscr (frame_scr hpre hS hin.1 hin.2)
    · exact hout hin
    · exact harm hin
  · rw [hsub i hi] at hout
    obtain ⟨hown, hscr, -, -⟩ := hb (o + i) (by omega)
    exact hscr (out_scr hout hown)

end

end

end ProverX64V3Clmul.Shim.DecodeHint
