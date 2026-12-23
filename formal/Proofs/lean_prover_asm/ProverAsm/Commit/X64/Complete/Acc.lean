module

public import ProverAsm.Commit.X64.Complete.CallPre
public import ProverAsm.Keccak.X64.HashManyIn
public import Elf.X64.Sym.Cfg.AccStep
public import Elf.X64.Sym.WalkIn

/-!
# `MerkleBuilder::complete`'s accesses

What `complete`'s own code reads (`completeRd`) and writes (`completeWr`): it writes its stack (the frame,
`hash_many_from_state_uninit`'s stack and the return address); it reads besides the builder, the counters'
outer box, the tables and `memcpy`'s GOT slot (`hash_many_from_state_uninit`'s). Neither holds a node or a
counter: `complete` accesses the nodes only through `hash_many_from_state_uninit`, a counter only by its
`lock xadd`, outside these sets.

A group's climb (`L`, `F`, `n`: `n` nodes of level `L` from node `F`) starts at node `F₀` and goes `H` levels up
(`climbOf`: a whole level from `0` to the root, else from `F` while it fills batches of four). Its
`hash_many_from_state_uninit` calls write the band of levels `L + 1` to `L + H` above it (`climbBand`) and read
the band and its `n` nodes of `L`: `completeWrG` and `completeRdG` are `complete`'s accesses during that climb.
A band node has one writer: two groups apart have bands apart.

The step lemmas of `complete` hold under any step relation `tr` that takes every step of `complete`'s own code
reading only `completeRd c` and writing only `completeWr c` (`Lift`), `hash_many_from_state_uninit` meeting
its contract when called within the group's sets (`HashManyR`): under `step1` (`lift_step1`, `HashManySpec.toR`)
they are the contract's, under `step0In` within larger sets (`lift_step0In`, `HashManySpecIn.toR`) the confined
ones.

- `PreC.cut_in`: a cut's frame (region 0) and builder (region 1, read only) are within the sets, its other
  regions given (coverage);
- `PreC.call_acc`: a call of `hash_many_from_state_uninit` from the frame's base on a level of a group's climb
  accesses only the group's sets.

`Keep/CompleteBand.lean` takes the band node by node: in the nodes' buffer, and apart between groups.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak ProverAsm.Keccak.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **What `complete`'s own code writes**: its stack and return address. -/
def completeWr (c : Call) (q : BitVec 64) : Prop :=
  scratchRet c.m0 c.S q

/-- **What `complete`'s own code reads**: what it writes, the builder, the counters' outer box, the tables and
`memcpy`'s GOT slot. -/
def completeRd [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop :=
  completeWr c q ∨ InRange c.p builderBytes q ∨ InRange c.up (16 * c.ups.length) q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

/-- **A group's climb**: its first node and height. A whole level (`n` the width of `L`) climbs from node `0`
to the root, a group below from `F` while it fills batches of four (`climbHeight 4`). -/
def Call.climbOf (c : Call) (L F n : Nat) : Nat × Nat :=
  if n = c.N >>> L then (0, Nat.log2 n) else (F, climbHeight 4 n)

/-- **The band a group's climb writes**: for each of its levels `L + e + 1` the parents of its nodes. -/
def climbBand (c : Call) (L F n : Nat) (q : BitVec 64) : Prop :=
  ∃ e < (c.climbOf L F n).2,
    InRange (c.nodeAddr (L + e + 1) ((c.climbOf L F n).1 >>> (e + 1))) (32 * (n >>> (e + 1))) q

/-- **What `complete` writes during a group's climb**: its stack and the climb's band. -/
def completeWrG (c : Call) (L F n : Nat) (q : BitVec 64) : Prop :=
  completeWr c q ∨ climbBand c L F n q

/-- **What `complete` reads during a group's climb**: what its own code reads, the climb's band and the group's
nodes. -/
def completeRdG [Kraken.Labels] (c : Call) (L F n : Nat) (q : BitVec 64) : Prop :=
  completeRd c q ∨ climbBand c L F n q ∨ InRange (c.nodeAddr L (c.climbOf L F n).1) (32 * n) q

/-- A group's sets hold `complete`'s own code's reads. -/
theorem completeRdG_of [Kraken.Labels] {c : Call} {L F n : Nat} {q : BitVec 64} (h : completeRd c q) :
    completeRdG c L F n q := .inl h

/-- A group's sets hold `complete`'s own code's writes. -/
theorem completeWrG_of {c : Call} {L F n : Nat} {q : BitVec 64} (h : completeWr c q) :
    completeWrG c L F n q := .inl h

/-- A whole level's climb does not depend on the group's first node. -/
theorem Call.climbOf_whole {c : Call} {L F F' n : Nat} (hn : n = c.N >>> L) :
    c.climbOf L F n = c.climbOf L F' n := by
  simp [Call.climbOf, hn]

section
variable [Host] {c : Call}

/-- A step relation `tr` that takes every step reading only `completeRd c` and writing only `completeWr c`. -/
abbrev Lift (c : Call) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ s P, step1Acc (completeRd c) (completeWr c) Host.exe s P → tr s P

/-- **`hash_many_from_state_uninit`'s contract under `tr`**, called within `complete`'s accesses during the
climb of the group `L`, `F`, `n`. -/
def HashManyR (c : Call) (L F n : Nat) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  SpecR tr (Kraken.label! hashManySym)
    (fun m ↦ HashManyPre c.S0 m ∧ (∀ q, hashManyRd c.S0 m q → completeRdG c L F n q) ∧
      ∀ q, hashManyWr c.S0 m q → completeWrG c L F n q)
    (HashManyPost c.S0)

/-- A whole level's `HashManyR` holds at any first node. -/
theorem HashManyR.whole {tr : MachineState → (MachineState → Prop) → Prop} {L F F' n : Nat}
    (h : HashManyR c L F n tr) (hn : n = c.N >>> L) : HashManyR c L F' n tr := by
  unfold HashManyR completeRdG completeWrG climbBand at *
  rwa [Call.climbOf_whole (F := F') (F' := F) hn]

/-- `step1` takes every step within `complete`'s accesses. -/
theorem lift_step1 : Lift c (step1 Host.exe) := fun _ _ h ↦ Kraken.Effects.AllAcc.all h

/-- `step0In` within sets holding `complete`'s accesses takes every step within them. -/
theorem lift_step0In {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, completeRd c q → Rd q)
    (hWr : ∀ q, completeWr c q → Wr q) : Lift c (step0In Host.exe rt Rd Wr) :=
  fun _ _ h ↦ .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h))

/-- `step0In` within sets holding a group's accesses takes every step of `complete`'s own code. -/
theorem lift_step0InG {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {L F n : Nat}
    (hRd : ∀ q, completeRdG c L F n q → Rd q) (hWr : ∀ q, completeWrG c L F n q → Wr q) :
    Lift c (step0In Host.exe rt Rd Wr) :=
  lift_step0In (fun q h ↦ hRd q (.inl h)) fun q h ↦ hWr q (.inl h)

/-- `hash_many_from_state_uninit`'s contract is its contract under `step1`. -/
theorem _root_.ProverAsm.Statement.Keccak.HashManySpec.toR {L F n : Nat} (h : HashManySpec c.S0) :
    HashManyR c L F n (step1 Host.exe) :=
  fun m hm ↦ h m hm.1

/-- `hash_many_from_state_uninit`'s confined contract is its contract under `step0In` within sets holding
`complete`'s accesses during a group's climb. -/
theorem _root_.ProverAsm.Keccak.X64.HashManySpecIn.toR {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {L F n : Nat}
    (hRd : ∀ q, completeRdG c L F n q → Rd q) (hWr : ∀ q, completeWrG c L F n q → Wr q)
    (h : HashManySpecIn c.S0) : HashManyR c L F n (step0In Host.exe rt Rd Wr) :=
  fun m ⟨hm, h1, h2⟩ ↦ h.specR m ⟨hm, fun q hq ↦ hRd q (h1 q hq), fun q hq ↦ hWr q (h2 q hq)⟩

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

/-- **A call of `hash_many_from_state_uninit`** from the frame's base, as `call_pre`, on level `t` of the climb
of the group `L`, `F`, `n` (`m` nodes of level `j = L + t` from `f`): its accesses are within the group's sets. -/
theorem call_acc {d : MachineData} (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz)
    {L F n t j f m : Nat} (hjt : j = L + t) (hft : f = (c.climbOf L F n).1 >>> t) (hmt : m = n >>> t)
    (ht : t < (c.climbOf L F n).2)
    (hrdi : reg d .rdi = c.nodeAddr j f) (hrsi : (reg d .rsi).toNat = 32 * m)
    (hrcx : reg d .rcx = (Kraken.label! zeroStateTable.1).toBitVec)
    (hr8 : reg d .r8 = c.nodeAddr (j + 1) (f / 2)) (hr9 : (reg d .r9).toNat = 32 * (m / 2)) :
    (∀ q, hashManyRd c.S0 d q → completeRdG c L F n q) ∧ ∀ q, hashManyWr c.S0 d q → completeWrG c L F n q := by
  subst hjt hft hmt
  have hwr : ∀ q, hashManyWr c.S0 d q → completeWrG c L F n q := by
    intro q hq
    rcases hq with hq | hq
    · obtain ⟨hS0, hS1⟩ := hp.stack_facts
      have := hp.stack
      have hd : (rspOf d).toNat = (rspOf c.m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
      refine .inl ?_
      unfold completeWr scratchRet at *
      rw [inRange_iff (by rw [toNat_sub_ofNat (by omega), hd]; omega), toNat_sub_ofNat (by omega), hd] at hq
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
      omega
    · rw [hr8, hr9] at hq
      exact .inr ⟨t, ht, by rw [Nat.shiftRight_succ, Nat.shiftRight_succ]; exact hq⟩
  refine ⟨fun q hq ↦ ?_, hwr⟩
  rcases hq with hq | hq | hq | hq | hq
  · rcases hwr q hq with h | h
    exacts [.inl (.inl h), .inr (.inl h)]
  · rw [hrdi, hrsi] at hq
    match t, ht, hq with
    | 0, _, hq => exact .inr (.inr (by simpa using hq))
    | e + 1, ht, hq => exact .inr (.inl ⟨e, by omega, hq⟩)
  · rw [hrcx] at hq
    exact .inl (.inr (.inr (.inr (.inl ⟨_, List.mem_cons_self, hq⟩))))
  · obtain ⟨t, ht, hq⟩ := hq
    exact .inl (.inr (.inr (.inr (.inl ⟨t, List.mem_cons_of_mem _ ht, hq⟩))))
  · exact .inl (.inr (.inr (.inr (.inr hq))))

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
    exact ⟨.inl h, fun _ ↦ h⟩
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
