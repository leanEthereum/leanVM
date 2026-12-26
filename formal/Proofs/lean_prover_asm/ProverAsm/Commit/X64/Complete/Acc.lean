module

public import ProverAsm.Commit.X64.Complete.CallPre
public import ProverAsm.Keccak.X64.HashManyIn
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn

/-!
# `MerkleBuilder::complete`'s accesses

What a call `c` of `complete` reads (`completeRd`) and writes (`completeWr`): it writes its stack (the frame,
`hash_many_from_state_uninit`'s stack and the return address) and the nodes' buffer; it reads besides the
builder, the counters' outer box, the tables and `memcpy`'s GOT slot (`hash_many_from_state_uninit`'s). Neither
holds a counter: `complete` accesses a counter only by its `lock xadd`, outside these sets.

The step lemmas of `complete` hold under any step relation `tr` that takes every step reading only
`completeRd c` and writing only `completeWr c` (`Lift`), `hash_many_from_state_uninit` meeting its contract
when called within them (`HashManyR`): under `step1` (`lift_step1`, `HashManySpec.toR`) they are the contract's,
under `step0In` within larger sets (`lift_step0In`, `HashManySpecIn.toR`) the confined ones.

- `PreC.cut_in`: a cut's frame (region 0) and builder (region 1, read only) are within the sets, its other
  regions given (coverage);
- `PreC.call_acc`: a call of `hash_many_from_state_uninit` from the frame's base accesses only the sets.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak ProverAsm.Keccak.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **What `complete` writes**: its stack and return address, and the nodes' buffer. -/
def completeWr (c : Call) (q : BitVec 64) : Prop :=
  scratchRet c.m0 c.S q ∨ InRange c.np (32 * c.len) q

/-- **What `complete` reads**: what it writes, the builder, the counters' outer box, the tables and `memcpy`'s
GOT slot. -/
def completeRd [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  completeWr c q ∨ InRange c.p builderBytes q ∨ InRange c.up (16 * c.ups.length) q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

section
variable [Host] {c : Call}

/-- A step relation `tr` that takes every step reading only `completeRd c` and writing only `completeWr c`. -/
abbrev Lift (c : Call) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ s P, step1Acc (completeRd c) (completeWr c) Host.exe s P → tr s P

/-- **`hash_many_from_state_uninit`'s contract under `tr`**, called within `complete`'s accesses. -/
def HashManyR (c : Call) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  SpecR tr (Kraken.label! hashManySym)
    (fun m ↦ HashManyPre c.S0 m ∧ (∀ q, hashManyRd c.S0 m q → completeRd c q) ∧
      ∀ q, hashManyWr c.S0 m q → completeWr c q)
    (HashManyPost c.S0)

/-- `step1` takes every step within `complete`'s accesses. -/
theorem lift_step1 : Lift c (step1 Host.exe) := fun _ _ h ↦ Kraken.Effects.AllAcc.all h

/-- `step0In` within sets holding `complete`'s accesses takes every step within them. -/
theorem lift_step0In {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, completeRd c q → Rd q)
    (hWr : ∀ q, completeWr c q → Wr q) : Lift c (step0In Host.exe rt Rd Wr) :=
  fun _ _ h ↦ .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h))

/-- `hash_many_from_state_uninit`'s contract is its contract under `step1`. -/
theorem _root_.ProverAsm.Statement.Keccak.HashManySpec.toR (h : HashManySpec c.S0) :
    HashManyR c (step1 Host.exe) :=
  fun m hm ↦ h m hm.1

/-- `hash_many_from_state_uninit`'s confined contract is its contract under `step0In` within sets holding
`complete`'s accesses. -/
theorem _root_.ProverAsm.Keccak.X64.HashManySpecIn.toR {rt : Runtime} {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, completeRd c q → Rd q) (hWr : ∀ q, completeWr c q → Wr q) (hb : rt.budget ≤ c.S0)
    (h : HashManySpecIn c.S0) : HashManyR c (step0In Host.exe rt Rd Wr) :=
  fun m ⟨hm, h1, h2⟩ ↦ h.specR hb m ⟨hm, fun q hq ↦ hRd q (h1 q hq), fun q hq ↦ hWr q (h2 q hq)⟩

end

section
variable [Host] {c : Call}

namespace PreC

variable (hp : PreC c)
include hp

/-- A byte of the frame is a byte of the call's stack. -/
theorem frame_scratch {i : Nat} (hi : i < fsz + 8) :
    scratchRet c.m0 c.S (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := hp.stack_facts
  have := hp.stack
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, hp.frame_toNat hi]
  omega

/-- **A call of `hash_many_from_state_uninit`** from the frame's base, as `call_pre`, on `m` nodes of level `j`
from `f`: its accesses are within `complete`'s. -/
theorem call_acc {h : Nat} (hN : c.N = 2 ^ h) {d : MachineData} (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz)
    {j f m : Nat} (hc : c.cut ≤ j) (hj : j + 1 ≤ h) (hm : m % 2 = 0) (hm0 : 0 < m) (hfm : f + m ≤ 2 ^ (h - j))
    (hrdi : reg d .rdi = c.nodeAddr j f) (hrsi : (reg d .rsi).toNat = 32 * m)
    (hrcx : reg d .rcx = (Kraken.label! zeroStateTable.1).toBitVec)
    (hr8 : reg d .r8 = c.nodeAddr (j + 1) (f / 2)) (hr9 : (reg d .r9).toNat = 32 * (m / 2)) :
    (∀ q, hashManyRd c.S0 d q → completeRd c q) ∧ ∀ q, hashManyWr c.S0 d q → completeWr c q := by
  have hpow : 2 ^ (h - j) = 2 * 2 ^ (h - (j + 1)) := by
    rw [show h - j = (h - (j + 1)) + 1 by omega, Nat.pow_succ]; omega
  have hwr : ∀ q, hashManyWr c.S0 d q → completeWr c q := by
    intro q hq
    rcases hq with hq | hq
    · obtain ⟨hS0, hS1⟩ := hp.stack_facts
      have := hp.stack
      have hd : (rspOf d).toNat = (rspOf c.m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
      refine .inl ?_
      unfold scratchRet at hq ⊢
      rw [inRange_iff (by rw [toNat_sub_ofNat (by omega), hd]; omega), toNat_sub_ofNat (by omega), hd] at hq
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
      omega
    · rw [hr8, hr9] at hq
      exact .inr (hp.slots_in hN (by omega) (by omega) (by omega) (by omega) hq)
  refine ⟨fun q hq ↦ ?_, hwr⟩
  rcases hq with hq | hq | hq | hq | hq
  · exact .inl (hwr q hq)
  · rw [hrdi, hrsi] at hq
    exact .inl (.inr (hp.slots_in hN hc (by omega) hm0 hfm hq))
  · rw [hrcx] at hq
    exact .inr (.inr (.inr (.inl ⟨_, List.mem_cons_self, hq⟩)))
  · obtain ⟨t, ht, hq⟩ := hq
    exact .inr (.inr (.inr (.inl ⟨t, List.mem_cons_of_mem _ ht, hq⟩)))
  · exact .inr (.inr (.inr (.inr hq)))

end PreC

end

section
variable [Host] {c : Call}

namespace PreC

/-- **Coverage**: at a cut whose regions are the frame, the builder (read only) and `ex`, each region is within
`complete`'s accesses, given `ex`'s. -/
theorem cut_in (hp : PreC c) {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx A P g st) {ex : List (Nat × Nat)}
    (hrs : A.rs = rs2 ++ ex) (hro : 1 ∈ A.ro)
    (hex : ∀ r (b : BitVec 64) n, (ex.map fun p => (g p.1, p.2))[r]? = some (b, n) → ∀ i < n,
      completeRd c (b + BitVec.ofNat 64 i) ∧ (r + 2 ∉ A.ro → completeWr c (b + BitVec.ofNat 64 i))) :
    A.In (completeRd c) (completeWr c) g := by
  intro r b n hb i hi
  rw [Cut.regions_get, hrs] at hb
  match r, hb with
  | 0, hb =>
    simp only [rs2, List.cons_append, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have h := hA.fixed.base_eq ▸ hp.frame_scratch hi
    exact ⟨.inl (.inl h), fun _ ↦ .inl h⟩
  | 1, hb =>
    simp only [rs2, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 5 = c.p from hA.fixed.regs .rdi]
    exact ⟨.inr (.inl (inRange_base_add hi)), fun h ↦ (h hro).elim⟩
  | r + 2, hb =>
    simp only [rs2, List.cons_append, List.getElem?_cons_succ, List.nil_append] at hb
    exact hex r b n (by rw [List.getElem?_map]; exact hb) i hi

/-- `cut_in` at a cut whose regions are the frame and the builder (read only). -/
theorem cut_in2 (hp : PreC c) {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx A P g st) (hrs : A.rs = rs2) (hro : 1 ∈ A.ro) :
    A.In (completeRd c) (completeWr c) g :=
  hp.cut_in hA (ex := []) (by rw [hrs, List.append_nil]) hro fun _ _ _ hb ↦ by simp at hb

end PreC

end

end

end ProverAsm.Commit.X64.Complete
