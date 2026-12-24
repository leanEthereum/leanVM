module

public import ProverAsm.Commit.X64.RunLayers.Driver.Head
public import ProverAsm.Commit.X64.RunLayers.Kit
public import Elf.X64.Got

/-!
# `run_layers`' driver: the entry

The outer memory (`Out`): the stack below the frame, down to `S` bytes below the entry RSP, and the buffer,
which `memcpy` and the closures write. Every cut carries `CutBase` with the buffer as the block: the direction
flag clear, memory as at the entry outside the buffer and the `S` bytes below the entry RSP.

`entry_at`: the entry cut from `RunLayersPre`; `entry_step`: the prologue's walk to `c8`, where the stack
arguments are region `2`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The buffer's bytes. -/
def bufLen (a : RunLayersArgs) : Nat := 8 * a.buf.length

/-- **The outer memory**: the stack below the frame, from `S` bytes below the entry RSP, and the buffer. -/
def Out (S : Nat) (a : RunLayersArgs) (m0 : MachineData) (x : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 224) x ∨ InRange a.bufPtr (bufLen a) x

/-- The facts every cut carries. -/
abbrev Base (S : Nat) (a : RunLayersArgs) (m0 d : MachineData) : Prop := CutBase S a.bufPtr (bufLen a) m0 d

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 224 labs

section
variable [Host] {k S : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- `RunLayersPre`'s stack, GOT, buffer and stack arguments. -/
theorem pre_mem (h : RunLayersPre S a m0) :
    m0.df = false ∧ StackOk m0 S ∧ GotAt m0 S ((a.bufPtr, bufLen a) ::
      (a.src.map fun s ↦ (s.1, 8 * s.2.length)).toList) ["memcpy"] ∧ OffStack m0 S a.bufPtr (bufLen a) ∧
      Mapped m0.dmem (runLayersArgs m0).1 48 ∧ NoWrap (rspOf m0) (8 + 48) ∧
      Apart (runLayersArgs m0).1 48 a.bufPtr (bufLen a) := by
  obtain ⟨hdf, -, hst, -, -, hgot, -, -, -, -, hob, -, -, -, -, -, -, -, -, -, hma, hnw, hap, -⟩ := h
  exact ⟨hdf, hst, hgot, hob, hma, hnw, hap⟩

/-- The stack's bounds at the entry. -/
theorem stack_facts (h : RunLayersPre S a m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_mem h).2.1.1, (pre_mem h).2.1.2.1⟩

/-- A range of the stack is data memory at the entry. -/
theorem stack_mapped (h : RunLayersPre S a m0) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    Mapped m0.dmem b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  intro i hi
  have := (pre_mem h).2.1.2.2 (b.toNat - ((rspOf m0).toNat - S) + i) (by omega)
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + i) =
      b + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by omega)]
    omega
  rwa [he] at this

/-- The outer memory, in numbers. -/
theorem out_iff (h : RunLayersPre S a m0) (hS : 224 ≤ S) {x : BitVec 64} :
    Out S a m0 x ↔ ((rspOf m0).toNat - S ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat - 224) ∨
      InRange a.bufPtr (bufLen a) x := by
  obtain ⟨hS0, -⟩ := stack_facts h
  unfold Out
  refine or_congr_left ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The buffer, in numbers: not wrapping, below the stack or above the return address. -/
theorem buf_off (h : RunLayersPre S a m0) :
    a.bufPtr.toNat + bufLen a ≤ 2 ^ 64 ∧
      (a.bufPtr.toNat + bufLen a ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ a.bufPtr.toNat) :=
  (offStack_iff (stack_facts h).1).mp (pre_mem h).2.2.2.1

/-- `memcpy`'s slot, in numbers: not wrapping, off the stack, apart from the buffer. -/
theorem got_off (h : RunLayersPre S a m0) :
    (gotAddr "memcpy").toNat + 8 ≤ 2 ^ 64 ∧
      ((gotAddr "memcpy").toNat + 8 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (gotAddr "memcpy").toNat) ∧
      Apart (gotAddr "memcpy") 8 a.bufPtr (bufLen a) := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, hnw, hap, hareas⟩ := (pre_mem h).2.2.1.1 "memcpy" (by simp)
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  exact ⟨hnw, by omega, hareas _ List.mem_cons_self⟩

/-- The stack arguments, in numbers: from the return address on, not wrapping, apart from the buffer. -/
theorem args_off (h : RunLayersPre S a m0) :
    (runLayersArgs m0).1.toNat = (rspOf m0).toNat + 8 ∧ (rspOf m0).toNat + 56 ≤ 2 ^ 64 ∧
      Apart (runLayersArgs m0).1 48 a.bufPtr (bufLen a) := by
  obtain ⟨-, -, -, -, -, hnw, hap⟩ := pre_mem h
  unfold NoWrap at hnw
  exact ⟨show (rspOf m0 + BitVec.ofNat 64 8).toNat = _ from toNat_add_ofNat _ _ (by omega), hnw, hap⟩

/-! ## The entry -/

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 224 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 224 r

theorem g0_18 : g0 m0 18 = gotAddr "memcpy" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [labs]⟩]
  rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 224, 232), (gotAddr "memcpy", 8)] := by
  show [(g0 m0 17, 232), (g0 m0 18, 8)] = _
  rw [g0_17, g0_18]

/-- **At the entry.** -/
theorem entry_at (h : RunLayersPre S a m0) (hS : 224 ≤ S) :
    At2 k m0 224 (Out S a m0) (fun _ _ ↦ False) entry (fun _ d ↦ Base S a m0 d) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hdf, -, hgot, -⟩ := pre_mem h
  obtain ⟨hgnw, hgs, hgb⟩ := got_off h
  obtain ⟨hbnw, hbs⟩ := buf_off h
  have h224 := rsp_sub (x := rspOf m0) (n := 224) (by omega)
  refine At2.entry2 ⟨fun r b n hr => ?_, fun r b n hr => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (fun w hw i hi => ?_) (fun r b n hr i hi hout => ?_) ⟨hdf, SameOutside.refl _ _⟩
  · rw [entry_regions] at hr
    match r, hr with
    | 0, hr => cases hr; rw [h224]; omega
    | 1, hr => cases hr; omega
  · rw [entry_regions] at hr
    match r, hr with
    | 0, hr => cases hr; exact stack_mapped h (by rw [h224]; omega) (by rw [h224]; omega)
    | 1, hr => cases hr; exact hgot.mapped (by simp)
  · have hr0 : r = 0 := by
      have : r ∉ [1] := hro
      have := regions_lt (B := entry.toCut) (g' := g0 m0) hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      have : entry.rs.length = 2 := rfl
      omega
    subst hr0
    rw [entry_regions] at hr hr'
    cases hr
    match r', hr' with
    | 0, _ => exact absurd rfl hne
    | 1, hr' => cases hr'; rw [h224]; omega
  · simp only [gotW, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 (0 + i)) = _
    rw [Env.base_eq (b := gotAddr "memcpy") (n := 8) (by erw [entry_regions]; rfl), Nat.zero_add]
    exact hgot.byte (by simp) hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    rw [out_iff h hS] at hout
    match r, hr' with
    | 0, hr' =>
      cases hr'
      rcases hout with hout | hout
      · rw [toNat_add_ofNat _ _ (by rw [h224]; omega), h224] at hout; omega
      · rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by rw [h224]; omega), h224] at hout; omega
    | 1, hr' =>
      cases hr'
      unfold Apart at hgb
      rcases hout with hout | hout
      · rw [toNat_add_ofNat _ _ (by omega)] at hout; omega
      · rw [inRange_iff hbnw, toNat_add_ofNat _ _ (by omega)] at hout; unfold bufLen at *; omega

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
