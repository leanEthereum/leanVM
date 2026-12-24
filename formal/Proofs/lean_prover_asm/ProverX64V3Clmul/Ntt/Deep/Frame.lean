module

public import ProverX64V3Clmul.Ntt.Deep.Facts
public import ProverX64V3Clmul.Ntt.Deep.Acc
public import ProverX64V3Clmul.Ntt.Deep.Walks
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Witness.X64.Tramp.Glue

/-!
# `DeepPass::in_place`'s closure: the frame and the entry

The frame is the `208` bytes below the entry's RSP and the return address (`fb`, `216` bytes, region `0` of
every cut). **The claim's own bytes** (`Own`): the frame, `memset`'s GOT slot, worker `0`'s `SCRATCH` cell and
the job's regions; every cut's region is among them. **The outer memory** (`Out`) is everything else: the
window, the sink's bytes, the heap, the runtime's memory, the lines, the callees' stack. So the cuts' frame
(`At2`) keeps only the claim's own bytes, and the claim's effect on the rest is `Acc`'s (`Deep.Acc`).

`entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one byteOf_eq)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- The frame's base: `208` bytes below the entry's RSP. -/
def fb : BitVec 64 := rspOf x.m0 - 208#64

section
variable [Kraken.Labels]

/-- **The claim's own bytes**: the frame, `memset`'s GOT slot, worker `0`'s cell, the job's regions. -/
def Own (p : BitVec 64) : Prop :=
  InRange x.fb 216 p ∨ InRange (gotAddr "memset") 8 p ∨ InRange x.cell0 scratchCellBytes p ∨ InRegions x.rs p

/-- **The outer memory**: all but the claim's own bytes. -/
def Out (p : BitVec 64) : Prop := ¬ x.Own p

/-- The entry's ghosts. -/
abbrev g0 : Nat → BitVec 64 := entryG x.m0 208 (gotLabs ["memset"])

end

end DCtx

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

theorem memset_mem : "memset" ∈ runtimeSyms := by decide

end

public section

namespace DCtx

section
variable [Host] {x : DCtx} (hx : x.Ok)
include hx

theorem Ok.fb_toNat : x.fb.toNat = (rspOf x.m0).toNat - 208 := by
  have := hx.S_le; have := hx.sr
  unfold fb
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **Byte `i` of the frame**: on the claim's stack. -/
theorem Ok.frameByte {i : Nat} (hi : i < 216) :
    (x.fb + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 208 + i ∧ scratchRet x.m0 x.S (x.fb + BitVec.ofNat 64 i) := by
  have := hx.S_le; have := hx.sr; have := hx.rsp_lt; have := hx.fb_toNat
  have e : (x.fb + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 208 + i := by
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  exact ⟨e, by rw [hx.scratchRet_iff, e]; omega⟩

/-- The frame's bytes are the claim's stack. -/
theorem Ok.frame_stack {p : BitVec 64} (hp : InRange x.fb 216 p) : scratchRet x.m0 x.S p := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact (hx.frameByte hi).2

theorem Ok.env_eq : reg x.m0 .rdi = x.env := hx.pre.1.1

omit hx in
/-- The word at RDI, the environment's: one of the job's regions. -/
theorem env_mem : (x.env, 8) ∈ x.rs := by simp [DArgs.rs]

theorem Ok.got : GotSlots x.σ0 x.m0.dmem := hx.rtAt.2.2

/-- A byte of the claim's stack is no GOT slot's byte. -/
theorem Ok.stack_got {p : BitVec 64} (hp : scratchRet x.m0 x.S p) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : gotAddr l + BitVec.ofNat 64 i ≠ p :=
  fun he ↦ (hx.offRt p (.inr hp)).2.1 l hl i hi (inRange_one.mpr he)

/-- A byte of the job's bytes is no GOT slot's byte. -/
theorem Ok.jb_got {p : BitVec 64} (hp : x.Jb p) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : gotAddr l + BitVec.ofNat 64 i ≠ p :=
  fun he ↦ (hx.offRt p (.inl hp)).2.1 l hl i hi (inRange_one.mpr he)

/-- The job's regions' bytes are off the claim's stack. -/
theorem Ok.rs_stack {p : BitVec 64} (hp : InRegions x.rs p) : ¬ scratchRet x.m0 x.S p := fun hs ↦
  hx.stackJ p hs (.inl (let ⟨r, hr, hin⟩ := hp; ⟨r, List.mem_append_left _ hr, hin⟩))

end

section
variable [Host] {k : Nat} {x : DCtx}

/-- The entry's regions: the frame, the word at RDI, `memset`'s GOT slot. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 216) ∨ (r = 1 ∧ b = g 5 ∧ n = 8) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) := by
  have h' : (entry.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [show entry.rs = [(17, 216), (5, 8), (18, 8)] from rfl] at h'
  match r, h' with
  | 0, h' => simp at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | r + 3, h' => simp at h'

theorem g0_17 : x.g0 17 = x.fb := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_5 : x.g0 5 = reg x.m0 .rdi := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_18 : x.g0 18 = gotAddr "memset" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

variable (hx : x.Ok)
include hx

theorem entry_wf : (entry.envAt k x.g0 x.m0).WFRo := by
  have hgot := hx.got
  have hi := DArgs.inv_iff.mp hx.inv
  have hfr : ∀ i < 216, scratchRet x.m0 x.S (x.g0 17 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [g0_17]; exact (hx.frameByte hi).2
  have henv : ∀ i < 8, InRegions x.rs (x.g0 5 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [g0_5, hx.env_eq]; exact ⟨_, (env_mem (x := x)), inRange_add' hi⟩
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi' ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr
      omega
    · rw [g0_5, hx.env_eq]; exact hx.nw _ (List.mem_append_left _ ((env_mem (x := x))))
    · rw [g0_18]; exact (hgot.1 _ memset_mem).2.1
  · show (x.m0.dmem.get? _).isSome
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact (hx.stack_safe (hfr i hi')).2.2.1
    · exact hi.1.rs_mapped (henv i hi')
    · rw [g0_18]; exact (hgot.1 _ memset_mem).1.1 i hi'
  · have ro : (entry.envAt k x.g0 x.m0).roRegions = [2] := rfl
    rw [ro] at hr
    rcases entry_regions h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases entry_regions h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first
      | exact absurd rfl hne
      | exact absurd (by decide) hr
      | refine apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ ?_
    · exact hx.rs_stack (henv j hj) (e ▸ hfr i hi)
    · rw [g0_18] at e; exact hx.stack_got (hfr i hi) memset_mem hj e.symm
    · exact hx.rs_stack (henv i hi) (e.symm ▸ hfr j hj)
    · rw [g0_18] at e
      exact hx.jb_got (p := x.g0 5 + BitVec.ofNat 64 i)
        (.inl (let ⟨r, hr, hin⟩ := henv i hi; ⟨r, List.mem_append_left _ hr, hin⟩)) memset_mem hj e.symm

/-- **The entry** is at the cut `entry`. -/
theorem entry_at : At2 k x.m0 208 x.Out NoH entry (fun _ _ ↦ True) x.g0 ⟨x.m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf hx) (entryGot_words fun l hl i hi ↦ by
      have hl' : l = "memset" := by simpa using hl
      subst hl'
      rw [byteOf_eq]
      exact ProverAsm.Runtime.WordAt.byte (hx.got.1 _ memset_mem).1 hi)
    (fun r b n h i hi ho ↦ ho (by
      rcases entry_regions (k := k) (d := x.m0) h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [show entryG x.m0 208 (gotLabs ["memset"]) 17 = x.fb from g0_17]; exact .inl (inRange_add' hi)
      · rw [show entryG x.m0 208 (gotLabs ["memset"]) 5 = reg x.m0 .rdi from g0_5, hx.env_eq]
        exact .inr (.inr (.inr ⟨_, (env_mem (x := x)), inRange_add' hi⟩))
      · rw [show entryG x.m0 208 (gotLabs ["memset"]) 18 = gotAddr "memset" from g0_18]
        exact .inr (.inl (inRange_add' hi)))) trivial

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
