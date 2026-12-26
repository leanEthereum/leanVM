module

public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# A leaf function's frame, objects and runtime, for its cut proofs

The facts the cut proofs of `start`'s small callees share (`VecWith`, `GrowOne`, `PushMut`). Such
a function keeps an `fsz`-byte frame below its entry RSP (its pushes, its locals and the return
slot of its calls), takes its caller's objects at argument registers (`objs`, each a register and
a byte count; region `j + 1` of its cuts is object `j`), and calls into the runtime with the rest
of its `S` bytes of stack.

- `FPre`: the runtime's precondition, the objects data memory, not wrapping, apart from each other
  and from the stack, none of the runtime's memory nor of its GOT slots.
- `Out`, `Ent`: the function's outer memory (the runtime's at the entry, the stack below the frame,
  the blocks `old` a callee may give back) and the bytes it owns.
- `entry_at`: the entry cut (`entryC`), its regions `frameRs`.
- `RtAt`, `rtpre_callee`, `scratch_out`, `handed_up`: the runtime across a call.
- `exit_rt`: a `ret` leaf whose writes lie in the frame and the writable objects `wr`.
-/

namespace ProverX64V3Clmul.Shim.Callees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)

@[expose] public section

/-! ## The objects -/

/-- The objects' addresses and byte counts in `m`. -/
def objAddrs (objs : List (Reg64 × Nat)) (m : MachineData) : List (BitVec 64 × Nat) :=
  objs.map fun o ↦ (reg m o.1, o.2)

/-- The regions of the function's cuts: the frame (`fsz` bytes and the return address), then the
objects. -/
def frameRs (fsz : Nat) (objs : List (Reg64 × Nat)) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) :: objAddrs objs m0

/-- The function's precondition, the runtime at `σ` with `S` bytes of stack: DF clear, the
runtime's precondition; the objects data memory, not wrapping, apart from the stack and from each
other, none of the runtime's memory nor of its GOT slots. -/
def FPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (objs : List (Reg64 × Nat))
    (m : MachineData) : Prop :=
  m.df = false ∧ RtPre rt S σ m ∧
    (∀ o ∈ objAddrs objs m, Mapped m.dmem o.1 o.2 ∧ NoWrap o.1 o.2 ∧
      Apart o.1 o.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < o.2, ¬σ.own (o.1 + BitVec.ofNat 64 i)) ∧ GotApart o.1 o.2) ∧
    (objAddrs objs m).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the blocks
`old` a callee may give back. -/
def Out (σ0 : RtState) (S fsz : Nat) (m0 : MachineData) (old : List (BitVec 64 × Nat))
    (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a ∨ InRegions old a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S fsz : Nat) (m0 : MachineData) (old : List (BitVec 64 × Nat))
    (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S fsz m0 old a

/-- The blocks `old` do not wrap and are apart from the stack, the return address included, and
from the objects. -/
def OldOk (S : Nat) (objs : List (Reg64 × Nat)) (old : List (BitVec 64 × Nat)) (m0 : MachineData) :
    Prop :=
  ∀ r ∈ old, NoWrap r.1 r.2 ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
    ∀ o ∈ objAddrs objs m0, Apart r.1 r.2 o.1 o.2

theorem oldOk_nil (S : Nat) (objs : List (Reg64 × Nat)) (m0 : MachineData) : OldOk S objs [] m0 :=
  fun _ h => by cases h

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots and the entry's threads (`RtTail`), its memory what it owned at the entry, was not data memory then or is in `old`. -/
def RtAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (old : List (BitVec 64 × Nat))
    (σ1 : RtState) (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ ProverAsm.Runtime.RtTail σ0 σ1 m0.dmem d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions old a

/-- The entry: the frame, the objects at their registers; the calls of its walks return to `ret`;
the read-only objects' regions `ro`. -/
def entryC (fsz : Nat) (objs : List (Reg64 × Nat)) (ret : Nat) (ro : List Nat := []) : Cut2 :=
  Cut2.entry fsz (objs.map fun o ↦ (o.1.idx, o.2)) [] [] ret ro

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (fsz : Nat) (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz []

/-- The ranges a walk may write: in the frame, or in an object of `wr` (region indices). -/
def okq (fsz : Nat) (objs : List (Reg64 × Nat)) (wr : List Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ fsz + 8)) ||
    (wr.contains q.1 && decide (q.2.2 ≤ ((objs[q.1 - 1]?).map (·.2)).getD 0) && q.1 != 0)

/-- The writable objects' bytes. -/
def WrIn (objs : List (Reg64 × Nat)) (wr : List Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  ∃ j ∈ wr, ∃ o, j ≠ 0 ∧ objs[j - 1]? = some o ∧ InRange (reg m0 o.1) o.2 a

theorem wrIn_one {r : Reg64} {n : Nat} {rest : List (Reg64 × Nat)} {m0 : MachineData}
    {a : BitVec 64} : WrIn ((r, n) :: rest) [1] m0 a ↔ InRange (reg m0 r) n a := by
  refine ⟨fun ⟨j, hj, o, _, ho, hin⟩ ↦ ?_, fun h ↦ ⟨1, List.mem_singleton_self _, (r, n), by decide,
    rfl, h⟩⟩
  rw [List.mem_singleton] at hj
  subst hj
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ho
  subst ho
  exact hin

theorem reg_idx_lt (r : Reg64) : r.idx < 18 := by cases r <;> decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf fsz : Nat} {σ0 : RtState} {m0 : MachineData}
  {objs : List (Reg64 × Nat)} {old : List (BitVec 64 × Nat)}

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : FPre rt S σ0 objs m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **A byte is the function's** when it is data memory, none of the runtime's, not in the stack
below the frame and not in `old`. -/
theorem ent_of (hpre : FPre rt S σ0 objs m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - fsz))
    (hold : ∀ r ∈ old, ¬InRange r.1 r.2 a) : Ent σ0 S fsz m0 old a := by
  have hS0 := hpre.2.1.1.1
  refine ⟨hmap, fun h => h.elim hown fun h => h.elim (fun hb => hst ?_) fun ⟨r, hr, h⟩ =>
    hold r hr h⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
  omega

/-- **The regions of the cuts are the function's**, do not wrap and are apart. -/
theorem frame_facts (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0) (hS : fsz ≤ S) :
    (∀ x ∈ frameRs fsz objs m0, NoWrap x.1 x.2 ∧
      ∀ i < x.2, Ent σ0 S fsz m0 old (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs fsz objs m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, hob, hpw⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlof := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  refine ⟨?_, List.pairwise_cons.mpr ⟨fun o ho ↦ ?_, hpw⟩⟩
  · intro x hx
    simp only [frameRs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨by unfold NoWrap; rw [hlof]; omega, fun i hi => ?_⟩
      have ht : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - fsz + i := by
        rw [toNat_add_ofNat _ _ (by omega), hlof]
      obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)
        (by omega) (by omega)
      refine ent_of (fsz := fsz) hpre hm ho (by dsimp only at hi ⊢; omega) fun r hr hin => ?_
      obtain ⟨hnw, hap, -⟩ := hold r hr
      unfold NoWrap at hnw
      unfold Apart at hap
      rw [hlo] at hap
      rw [inRange_nat hnw, ht] at hin
      omega
    · obtain ⟨hmo, hnwo, hapo, hono, -⟩ := hob x hx
      refine ⟨hnwo, fun i hi => ?_⟩
      have ht := toNat_off hnwo hi
      unfold Apart at hapo
      rw [hlo] at hapo
      refine ent_of (fsz := fsz) hpre (hmo i hi) (hono i hi) (by omega) fun r hr hin => ?_
      obtain ⟨hnw, -, hap⟩ := hold r hr
      have hap := hap x hx
      unfold NoWrap at hnw hnwo
      unfold Apart at hap
      rw [inRange_nat hnw, ht] at hin
      omega
  · obtain ⟨-, hnwo, hapo, -⟩ := hob o ho
    unfold Apart at hapo ⊢
    unfold NoWrap at hnwo
    rw [hlo] at hapo
    rw [hlof]
    omega

/-- **The entry's regions** are `frameRs`. -/
theorem entry_regions (fsz : Nat) (objs : List (Reg64 × Nat)) (ret : Nat) (ro : List Nat)
    (m0 : MachineData) : (entryC fsz objs ret ro).regions (g0 fsz m0) = frameRs fsz objs m0 := by
  show ((17, fsz + 8) :: ((objs.map fun o ↦ (o.1.idx, o.2)) ++ [])).map
    (fun p => (g0 fsz m0 p.1, p.2)) = _
  rw [List.append_nil, List.map_cons, List.map_map]
  unfold frameRs objAddrs
  congr 1
  refine List.map_congr_left fun o _ ↦ ?_
  show (entryG m0 fsz [] o.1.idx, o.2) = (reg m0 o.1, o.2)
  rw [entryG_low (reg_idx_lt o.1), fixedG_reg]

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0) (hS : fsz ≤ S)
    {rs : List (BitVec 64 × Nat)} (he : rs = frameRs fsz objs m0) {r : Nat} {b : BitVec 64}
    {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S fsz m0 old (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hold hS).1 _ (List.mem_of_getElem? h)

/-- **The entry.** -/
theorem entry_at (ret : Nat) (ro : List Nat) (hpre : FPre rt S σ0 objs m0)
    (hold : OldOk S objs old m0) (hS : fsz ≤ S) :
    At2 k m0 fsz (Out σ0 S fsz m0 old) NoH (entryC fsz objs ret ro) (fun _ d => d.df = false)
      (g0 fsz m0) ⟨m0, Host.addrOf k⟩ := by
  have he : ((entryC fsz objs ret ro).envAt k (g0 fsz m0) m0).regions = frameRs fsz objs m0 :=
    entry_regions fsz objs ret ro m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hold hS
  have hwf : ((entryC fsz objs ret ro).envAt k (g0 fsz m0) m0).WFRo :=
    wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)
  exact At2.entry2 (labs := []) (lw := []) hwf (fun _ hw => by cases hw)
    (fun _ _ _ hr i hi => (regions_ent hpre hold hS (entry_regions fsz objs ret ro m0) hr).2 i hi
      |>.2) hpre.1

/-! ## The runtime across the cuts -/

/-- A byte the runtime owned, that was not data memory or that is in `old` is not on the stack. -/
theorem not_stack (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0) {a : BitVec 64}
    (h : σ0.own a ∨ Unm m0 a ∨ InRegions old a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h | ⟨r, hr, hin⟩
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · obtain ⟨hnw, hap, -⟩ := hold r hr
    have hS0 := hpre.2.1.1.1
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    rw [inRange_nat hnw] at hin
    omega

omit [Host] in
/-- Such a byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a ∨ InRegions old a)
    (he : Ent σ0 S fsz m0 old a) : False := by
  rcases h with h | h | h
  · exact he.2 (.inl h)
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact he.2 (.inr (.inr h))

/-- **A callee's stack after the function's own calls**: entered with RSP `fsz` bytes below the
entry's, its `Sf` bytes and return address are the function's stack, none of it the runtime's at
`σ1` (`RtAt`: it owns only what it owned at the entry or what was not data memory). -/
theorem rtpre_at (hpre : FPre rt S σ0 objs m0) (hS : Sf + fsz ≤ S) (hf : 8 ≤ fsz)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : Kept m0.dmem d.dmem)
    {σ1 : RtState} (hrt : RtAt rt σ0 m0 [] σ1 d) : RtPre rt Sf σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hf' := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  have hin : ∀ a, scratchRet d Sf a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - fsz - Sf := by rw [rsp_sub (by omega), hf']
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨⟨by rw [hd, hf']; omega, by rw [hd, hf']; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1,
    fun a ha ho => ?_, hrt.2.2.1.1, fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  · have := hk _ (hmap (S - fsz - Sf + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sf + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hf']; omega), rsp_sub (by omega), hf',
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - fsz - Sf := by rw [rsp_sub (by omega), hf']
    rw [inRange_iff (by omega), h3] at ha
    have hst := stack_ok hpre (a := a) (by omega) (by omega)
    rcases hrt.2.2.2 a ho with h | h | ⟨_, hr, _⟩
    · exact hst.2 h
    · unfold Unm at h
      have := hst.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · cases hr

/-- **A callee's stack**: entered with RSP `fsz` bytes below the entry's, its `Sf` bytes and
return address are the function's stack. -/
theorem rtpre_callee (hpre : FPre rt S σ0 objs m0) (hS : Sf + fsz ≤ S) (hf : 8 ≤ fsz)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sf σ0 d :=
  rtpre_at hpre hS hf hd hk
    ⟨hinv, ProverX64V3Clmul.Runtime.LiveApart.of_kept hpre.2.1.2.2.1 hk, .refl hgs, fun _ h ↦ .inl h⟩

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : FPre rt S σ0 objs m0) (hS : Sf + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratch d Sf a) :
    Out σ0 S fsz m0 old a := by
  have hS0 := hpre.2.1.1.1
  have hf' := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf).toNat =
      (rspOf m0).toNat - fsz - Sf := by rw [rsp_sub (by omega), hf']
  rw [inRange_iff (by omega), h3] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit [Host] in
/-- A range of `okq` is inside its region. -/
theorem okq_size {wr : List Nat} {q : Nat × Nat × Nat} (h : okq fsz objs wr q = true) {b : BitVec 64}
    {sz : Nat} (hb : (frameRs fsz objs m0)[q.1]? = some (b, sz)) :
    q.2.2 ≤ sz ∧ (q.1 = 0 ∨ (q.1 ∈ wr ∧ q.1 ≠ 0)) := by
  rcases q with ⟨_ | j, lo, hi⟩
  · simp only [okq, frameRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h hb
    obtain ⟨-, rfl⟩ := hb
    simp at h
    exact ⟨h, .inl rfl⟩
  · simp only [okq, frameRs, objAddrs, List.getElem?_cons_succ, List.getElem?_map,
      Nat.add_one_sub_one] at h hb
    cases ho : objs[j]? with
    | none => rw [ho] at hb; cases hb
    | some o =>
      rw [ho] at hb
      simp only [ho] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, rfl⟩ := hb
      simp only [Option.map_some, Option.getD_some, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem, bne_iff_ne,
        ne_eq] at h
      rcases h with ⟨h, -⟩ | ⟨⟨hm, h⟩, hne⟩
      · exact absurd h (by omega)
      · exact ⟨h, .inr ⟨hm, hne⟩⟩

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0) (hS : fsz ≤ S)
    {wr : List Nat} {env : Env} (he : env.regions = frameRs fsz objs m0)
    {L : List (Nat × Nat × Nat)} (hL : L.all (okq fsz objs wr) = true) {a : BitVec 64}
    (h : InLim env L a) : Ent σ0 S fsz m0 old a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hsz := (okq_size (List.all_eq_true.mp hL q hq) (he ▸ hb)).1
  obtain ⟨hnw, hent⟩ := regions_ent hpre hold hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte the walk wrote is on the stack with the return address, or a writable object's; in
the frame's first `fsz` bytes, on the scratch stack. -/
theorem inLim_out (hpre : FPre rt S σ0 objs m0) (hS : fsz ≤ S) {wr : List Nat} {env : Env}
    (he : env.regions = frameRs fsz objs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (okq fsz objs wr) = true) {a : BitVec 64} (h : InLim env L a) :
    (scratchRet m0 S a ∨ WrIn objs wr m0 a) ∧
      (L.all (fun q => q.1 != 0 || decide (q.2.2 ≤ fsz)) = true →
        scratch m0 S a ∨ WrIn objs wr m0 a) := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, hob, -⟩ := id hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hf' := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨hsz, hq0⟩ := okq_size (List.all_eq_true.mp hL q hq) (he ▸ hb)
  rw [he] at hb
  rcases q with ⟨_ | j, lo, hi⟩
  · simp only [frameRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2 hsz
    rw [hf'] at h1 h2
    refine ⟨.inl ?_, fun hL' => .inl ?_⟩
    · unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · have := List.all_eq_true.mp hL' _ hq
      simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
  · obtain ⟨hm, -⟩ := hq0.resolve_left (by simp)
    simp only [frameRs, objAddrs, List.getElem?_cons_succ, List.getElem?_map] at hb
    cases ho : objs[j]? with
    | none => rw [ho] at hb; cases hb
    | some o =>
      rw [ho] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2 hsz
      have hnwo : NoWrap (reg m0 o.1) o.2 := (hob (reg m0 o.1, o.2) (List.mem_map.mpr ⟨o, List.mem_of_getElem? ho, rfl⟩)).2.1
      have : InRange (reg m0 o.1) o.2 a := by rw [inRange_nat hnwo]; omega
      have hw : WrIn objs wr m0 a := ⟨j + 1, hm, o, by omega, by simpa using ho, this⟩
      exact ⟨.inr hw, fun _ => .inr hw⟩

/-- A byte a walk wrote is no byte of the runtime's GOT slots. -/
theorem inLim_not_got (hpre : FPre rt S σ0 objs m0) (hS : fsz ≤ S) {wr : List Nat} {env : Env}
    (he : env.regions = frameRs fsz objs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (okq fsz objs wr) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  rcases (inLim_out hpre hS he hL h).1 with h | ⟨j, -, o, -, ho, hin⟩
  · exact hpre.2.1.2.2.2.2.2 l hl i hi h
  · exact (hpre.2.2.1 _ (List.mem_map.mpr ⟨o, List.mem_of_getElem? ho, rfl⟩)).2.2.2.2 l hl i hi hin

/-- `RtAt` across writes to the function's bytes, none of the runtime's GOT slots. -/
theorem RtAt.frame {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 old σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → Ent σ0 S fsz m0 old a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 m0 old σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hw => not_ent (hrt.2.2.2 a ha) (hW a hw),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverAsm.Runtime.RtTail.frame hrt.2.2.1 hso hgot, hrt.2.2.2⟩

/-- **A `ret` leaf**, its writes in the frame's first `fsz` bytes and the writable objects `wr`:
the return, DF clear, the runtime at `σ1`, the frame as `RtPost` says. -/
theorem exit_rt_rt (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0) (hS : fsz ≤ S)
    {wr : List Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 fsz (Out σ0 S fsz m0 old) NoH c P g st (rtRel σ0.own))
    (hreg : c.regions g = frameRs fsz objs m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk fsz c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all (okq fsz objs wr) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ fsz)) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 m0 old σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 m0 old σ1 st'.data ∧
      RtPost rt S σ0 σ1 (fun a ↦ WrIn objs wr m0 a ∨ InRegions old a) m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent σ0 S fsz m0 old) ∧
      Kept st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all (okq fsz objs wr) = true := by
    rw [List.all_eq_true] at hL ⊢
    exact fun q hq => hL q (List.mem_append_right _ hq)
  have hrt' := hrt.frame hso (hm.kept_ro hA.wf) (fun a h => inLim_ent hpre hold hS hreg hlimq h)
    (inLim_not_got hpre hS hreg hlimq)
  have hS0 := hpre.2.1.1.1
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨rtPost_saved h3 fun _ h => h, hrt'.1, hrt'.2.1,
    h4.mono fun a h => ?_, fun a ha => ?_, hrt'.2.2.1⟩, hso.mono fun a h => inLim_ent hpre hold hS hreg hlimq h,
    hm.kept_ro hA.wf⟩
  · rcases h with h | h | h | h
    · rcases (inLim_out hpre hS hreg hL h).2 hL' with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl h)))
    · exact h.elim
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- `exit_rt_rt` for cuts that keep all data memory. -/
theorem exit_rt (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0) (hS : fsz ≤ S)
    {wr : List Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 fsz (Out σ0 S fsz m0 old) NoH c P g st) (hreg : c.regions g = frameRs fsz objs m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk fsz c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all (okq fsz objs wr) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ fsz)) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 m0 old σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 m0 old σ1 st'.data ∧
      RtPost rt S σ0 σ1 (fun a ↦ WrIn objs wr m0 a ∨ InRegions old a) m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent σ0 S fsz m0 old) ∧
      Kept st.data.dmem st'.data.dmem :=
  exit_rt_rt hpre hold hS hA.toRel hreg hm hpc hok hL hL' hdf hrt

/-- **A block a callee handed out** is one handed out to the function, its gift `G` in `G'`, in
`old`. -/
theorem handed_up (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0)
    {G G' : BitVec 64 → Prop} (hG : ∀ a, G a → G' a) (hG' : ∀ a, G' a → InRegions old a)
    {σ1 : RtState} {d1 d2 : MachineData} (hk1 : Kept m0.dmem d1.dmem) {q : BitVec 64} {n : Nat}
    (h : Handed Sf σ0 σ1 G d1 d2 q n) : Handed S σ0 σ1 G' m0 d2 q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
      G' (q + BitVec.ofNat 64 i) :=
    h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr (hG _ h))
  refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), h2,
    fun hs => ?_⟩
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  exact not_stack hpre hold (h1'.imp_right (Or.imp_right (hG' _))) (by omega) (by omega)

end

/-! ## Words and ranges -/

/-- An 8-byte load of the environment is the word there. -/
theorem load8 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 8 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast,
    ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A word a leaf wrote, as `WordAt`. -/
theorem wordAt_leaf [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData}
    (hm : Match env S' m) {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n)
    (hw : ∀ t < 8, findWrite r (off + t) S'.mem = some (v, t)) :
    WordAt m.dmem (b + BitVec.ofNat 64 off) 8 (v.eval env).toNat :=
  wordAt_of_byteOf fun t ht ↦ by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hm.mem r b n hb (off + t) (by omega)]
    unfold memByte
    rw [hw t ht]
    simp

/-- A `Handed` block stays handed out across later memory that keeps data memory. -/
theorem handed_kept {S' : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m1 m2 : MachineData}
    {q : BitVec 64} {n : Nat} (h : Handed S' σ σ' G m m1 q n) (hk : Kept m1.dmem m2.dmem) :
    Handed S' σ σ' G m m2 q n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, h.2.2⟩

/-- A byte of `n` from `a`, not wrapping around, is `a` plus an offset below `n`. -/
theorem inRange_exists' {a p : BitVec 64} {n : Nat} (hnw : NoWrap a n) (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j := by
  unfold NoWrap at hnw
  rw [inRange_nat hnw] at h
  exact addr_of_range h.1 h.2

/-- Two ranges, the second not wrapping, neither empty, that share no byte are apart. -/
theorem apart_of_disj {x y : BitVec 64} {n n' : Nat} (hy : NoWrap y n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n, ¬InRange y n' (x + BitVec.ofNat 64 i)) :
    Apart x n y n' := by
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := NativeRustcX64.Sym.Cfg.common_of_not_apart hn hn' hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x) (a := a) (n := n) h1 h2
  exact h i hi ((inRange_nat hy).mpr ⟨h3, h4⟩)

/-! ## The hole (decision 11) -/

/-- **A walk's leaf leaves the hole as it was**: it changes only its regions, which are data
memory where it starts (`Match.outside`, `Env.WFRo.mapped`). -/
theorem hole_match [Kraken.Labels] {m0 d d' : MachineData} {env : Env} {S' : SState} (hh : HoleKept m0 d)
    (hwf : env.WFRo) (h0 : env.mem0 = d.dmem) (hm : Match env S' d') : HoleKept m0 d' := by
  intro p hp hn
  have hnd := hh p hp hn
  rw [hm.outside p fun r b n hr ⟨h1, h2⟩ ↦ ?_, h0]
  · exact hnd
  · have hb := hwf.noWrap r b n hr
    have := hwf.mapped r b n hr (p.toNat - b.toNat) (by omega)
    have e : b + BitVec.ofNat 64 (p.toNat - b.toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.toNat - b.toNat < 2 ^ 64),
        show b.toNat + (p.toNat - b.toNat) = p.toNat by omega]
      exact Nat.mod_eq_of_lt p.isLt
    rw [h0, e, Option.isNone_iff_eq_none.mp hnd] at this
    cases this

/-- **A change of bytes that were data memory at the entry leaves the hole as it was.** -/
theorem hole_ent {m0 d d' : MachineData} {W : BitVec 64 → Prop} (hh : HoleKept m0 d)
    (hso : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → (m0.dmem.get? a).isSome) :
    HoleKept m0 d' := fun p hp hn ↦ by
  rw [hso p fun hw ↦ by
    have := hW p hw
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this]
  exact hh p hp hn

end

end ProverX64V3Clmul.Shim.Callees
