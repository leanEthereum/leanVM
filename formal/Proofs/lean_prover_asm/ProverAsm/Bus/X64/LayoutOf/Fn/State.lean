module

public import ProverAsm.Bus.X64.LayoutOf.Body.Rules
import ProverAsm.Heavy

/-!
# A function of the prover between its calls

The same bookkeeping as `Body/Held.lean`, for any function: a frame of `F` bytes, the caller's ranges `wl` that it
writes, and the live blocks `gv` that its caller gives up. The code may read and write any part of a block that it
owns: the open ranges `op` lie in its live blocks `bl`, and `P` says what the rest of `bl` holds.

- `Pm`, `Pm.Ok`: a call and what it needs;
- `HeldO bl op P σ d`: the state between two calls;
- `HeldO.leaf`, `HeldO.move`, `HeldO.call`: across the function's own writes, with other ranges open, across a call;
- `HeldO.eff`: what the function did, at its return.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (SwapLive)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff live_apart inRegions_append inRegions_perm inRegions_nil some_of_not_none
  scratchRet_of_scratch)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff scratchRet_iff inRange_num toNat_sub_of_le stackOk_mapped
  not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A call of a function**: the runtime `rt`, `S` bytes of stack, a frame of `F` bytes, the runtime's state `σ0` and
the
machine's `m0` at the entry; the caller's ranges `wl` that the function writes; the caller's live blocks `gv` that it
may free or move; the other live blocks `r0`. -/
structure Pm where
  rt : Runtime
  S : Nat
  F : Nat
  σ0 : RtState
  m0 : MachineData
  wl : List Blk
  gv : List Blk
  r0 : List Blk

/-- The frame's base. -/
def Pm.base (z : Pm) : BitVec 64 := rspOf z.m0 - BitVec.ofNat 64 z.F

/-- A byte that the runtime may hand out in the call. -/
def Pm.Src (z : Pm) (a : BitVec 64) : Prop := z.σ0.own a ∨ (z.m0.dmem.get? a).isNone ∨ InRegions z.gv a

/-- A byte of the frame or of the ranges `wl`. -/
def Pm.Mine (z : Pm) (a : BitVec 64) : Prop := InRange z.base z.F a ∨ InRegions z.wl a

/-- What the function may write of its caller's memory. -/
def Pm.Wr (z : Pm) (a : BitVec 64) : Prop := scratch z.m0 z.S a ∨ InRegions z.wl a

section
variable [Kraken.Labels]

/-- **What a call needs.** -/
structure Pm.Ok (z : Pm) : Prop where
  pre : RtPre z.rt z.S z.σ0 z.m0
  hF : z.F ≤ z.S
  df : z.m0.df = false
  live : z.σ0.live.Perm (z.gv ++ z.r0)
  wl : ∀ a, InRegions z.wl a → (z.m0.dmem.get? a).isSome ∧ ¬ z.Src a ∧ ¬ scratchRet z.m0 z.S a ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a
  gv : ∀ a, InRegions z.gv a → ¬ scratchRet z.m0 z.S a

/-- The ranges `op` lie in the blocks `bl` and are pairwise apart. -/
def OpIn (bl op : List Blk) : Prop :=
  (∀ r ∈ op, 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ a, InRange r.1 r.2 a → InRegions bl a) ∧
    op.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- **The state between the function's calls**, in `d`, the runtime at `σ`: the live blocks are `bl` and the caller's
others; `P` holds in each memory that agrees with `d` on `bl` outside the open ranges `op`. -/
structure HeldO (z : Pm) (bl op : List Blk) (P : DataMem → Prop) (σ : RtState) (d : MachineData) : Prop where
  df : d.df = false
  hole : HoleKept z.m0 d
  frame : Frame z.rt z.σ0 σ z.Wr (InRegions z.gv) z.m0 d
  live : σ.live.Perm (bl ++ z.r0)
  new : ∀ b ∈ bl, ∀ a, InRange b.1 b.2 a → z.Src a
  opn : OpIn bl op
  box : ∀ d' : DataMem, (∀ a, InRegions bl a → ¬ InRegions op a → d'.get? a = d.dmem.get? a) → P d'

end

end

public section

variable [Kraken.Labels] {z : Pm} {Sc : Nat} {σ σ2 : RtState} {d d' d2 : MachineData}
  {bl op bl' op' gone came rest : List Blk} {P P' : DataMem → Prop} {W : BitVec 64 → Prop}

/-! ## The entry's memory -/

theorem Pm.Ok.stack (C : z.Ok) : z.S ≤ (rspOf z.m0).toNat ∧ (rspOf z.m0).toNat + 8 ≤ 2 ^ 64 ∧ z.F ≤ z.S ∧
    z.base.toNat = (rspOf z.m0).toNat - z.F :=
  ⟨C.pre.1.1, C.pre.1.2.1, C.hF, toNat_sub_of_le (C.hF.trans C.pre.1.1)⟩

/-- A byte of the call's stack: data memory, none that the runtime may hand out, none of its GOT slots. -/
theorem Pm.Ok.stack_byte (C : z.Ok) {a : BitVec 64} (ha : scratchRet z.m0 z.S a) :
    (z.m0.dmem.get? a).isSome ∧ ¬ z.Src a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  have hm := stackOk_mapped C.pre.1 ha
  refine ⟨hm, ?_, fun l hl i hi he ↦ C.pre.2.2.2.2.2 l hl i hi (he ▸ ha)⟩
  rintro (h | h | h)
  · exact C.pre.2.2.2.1 a ha h
  · exact not_isNone_of_isSome hm h
  · exact C.gv a h ha

theorem Pm.Ok.frame_scratch (C : z.Ok) {a : BitVec 64} (ha : InRange z.base z.F a) : scratch z.m0 z.S a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [inRange_num h4 (by omega)] at ha
  rw [scratch_iff h1]
  omega

theorem Pm.Ok.mine (C : z.Ok) {a : BitVec 64} (ha : z.Mine a) :
    (z.m0.dmem.get? a).isSome ∧ ¬ z.Src a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧
      z.Wr a := by
  rcases ha with ha | ha
  · have hs := C.frame_scratch ha
    obtain ⟨h1, h2, h3⟩ := C.stack_byte (scratchRet_of_scratch hs)
    exact ⟨h1, h2, h3, .inl hs⟩
  · obtain ⟨h1, h2, -, h3⟩ := C.wl a ha
    exact ⟨h1, h2, h3, .inr ha⟩

/-- A byte of the stack that a callee entered at the frame's base may use. -/
theorem Pm.Ok.callee_stack (C : z.Ok) (hr : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S) {a : BitVec 64}
    (ha : scratchRet d Sc a) : scratchRet z.m0 z.S a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [scratchRet_iff (by rw [hr, h4]; omega) (by rw [hr, h4]; omega), hr, h4] at ha
  rw [scratchRet_iff h1 h2]
  omega

theorem Pm.Ok.callee_out (C : z.Ok) (hr : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S) {a : BitVec 64}
    (ha : scratch d Sc a) : InRange (rspOf z.m0 - BitVec.ofNat 64 z.S) (z.S - z.F) a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [scratch_iff (by rw [hr, h4]; omega), hr, h4] at ha
  rw [inRange_num (toNat_sub_of_le h1) (by omega)]
  omega

/-! ## The state -/

theorem HeldO.own (H : HeldO z bl op P σ d) {a : BitVec 64} (h : σ.own a) : z.Src a := H.frame.2.2.2.2.1 a h

theorem HeldO.none_now (H : HeldO z bl op P σ d) {a : BitVec 64} (h : (d.dmem.get? a).isNone = true) : z.Src a := by
  rcases H.frame.none_at h with (h | h) | h
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem HeldO.kept (H : HeldO z bl op P σ d) {a : BitVec 64} (h : ¬ z.Src a) : (d.dmem.get? a).isSome = true :=
  some_of_not_none fun hn ↦ h (H.none_now hn)

/-- **A byte outside what the function writes keeps the entry's value.** -/
theorem HeldO.same (H : HeldO z bl op P σ d) {a : BitVec 64} (h : ¬ z.Src a) (hw : ¬ z.Wr a) :
    d.dmem.get? a = z.m0.dmem.get? a :=
  H.frame.2.2.2.1 a fun h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact h (.inl h')
    · exact hw h'
    · exact h (.inr (.inr h'))
    · exact h (.inr (.inl h'))

theorem HeldO.apart (H : HeldO z bl op P σ d) : LiveApart σ d.dmem := H.frame.2.2.1

theorem HeldO.got (H : HeldO z bl op P σ d) : GotSlots σ d.dmem := H.frame.2.2.2.2.2.1

theorem HeldO.block (H : HeldO z bl op P σ d) {b : Blk} (hb : b ∈ bl) : b ∈ σ.live :=
  H.live.mem_iff.mpr (List.mem_append_left _ hb)

/-- A byte of the function's blocks: data memory, not the runtime's, none of its GOT slots. -/
theorem HeldO.block_byte (H : HeldO z bl op P σ d) {a : BitVec 64} (ha : InRegions bl a) :
    (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧ z.Src a := by
  obtain ⟨b, hb, hba⟩ := ha
  have hl := H.block hb
  refine ⟨?_, ?_, fun l hl' i hi he ↦ H.got.2.1 b hl l hl' i hi (he ▸ hba), H.new b hb a hba⟩
  · obtain ⟨i, hi, rfl⟩ := range_offset hba
    exact (H.apart.2.2 b hl).1 i hi
  · obtain ⟨i, hi, rfl⟩ := range_offset hba
    exact H.apart.1 b hl i hi

theorem HeldO.op_byte (H : HeldO z bl op P σ d) {a : BitVec 64} (ha : InRegions op a) : InRegions bl a :=
  let ⟨r, hr, h⟩ := ha
  (H.opn.1 r hr).2.2 a h

theorem opIn_nil {bl : List Blk} : OpIn bl [] := ⟨(fun _ h ↦ nomatch h), .nil⟩

/-- **The entry.** -/
theorem Pm.Ok.held (C : z.Ok) (hP : ∀ d' : DataMem, (∀ a, InRegions z.gv a → d'.get? a = z.m0.dmem.get? a) → P d') :
    HeldO z z.gv [] P z.σ0 z.m0 :=
  ⟨C.df, fun _ _ h ↦ h, .refl C.pre, C.live, fun b hb _ ha ↦ .inr (.inr ⟨b, hb, ha⟩), opIn_nil,
    fun d' h ↦ hP d' fun a ha ↦ h a ha inRegions_nil⟩

/-- **Across the function's own writes `W`**, in the frame, the ranges `wl` and the open ranges. -/
theorem HeldO.leaf (H : HeldO z bl op P σ d) (C : z.Ok) (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem W) (hdf : d'.df = d.df) (hW : ∀ a, W a → z.Mine a ∨ InRegions op a) :
    HeldO z bl op P σ d' := by
  have hb : ∀ a, W a → (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧ (z.Wr a ∨ z.Src a) ∧
      (InRegions bl a → InRegions op a) := fun a ha ↦ by
    rcases hW a ha with h | h
    · obtain ⟨-, h2, h3, h4⟩ := C.mine h
      exact ⟨H.kept h2, fun ho ↦ h2 (H.own ho), h3, .inl h4, fun hx ↦ absurd (H.block_byte hx).2.2.2 h2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := H.block_byte (H.op_byte h)
      exact ⟨h1, h2, h3, .inr h4, fun _ ↦ h⟩
  have hf := H.frame.ext hk hw (fun p hp ↦ (hb p hp).2.1) fun l hl i hi h ↦ (hb _ h).2.2.1 l hl i hi rfl
  refine ⟨hdf.trans H.df, H.hole.trans (HoleKept.of_sameOutside hw fun a ha ↦ (hb a ha).1),
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.mono fun a h ↦ ?_, hf.2.2.2.2⟩, H.live, H.new, H.opn, fun d'' h ↦
      H.box d'' fun a ha hn ↦ (h a ha hn).trans (hw a fun hx ↦ hn ((hb a hx).2.2.2.2 ha))⟩
  rcases h with h | (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rcases (hb a h).2.2.2.1 with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **Other ranges open.** -/
theorem HeldO.move (H : HeldO z bl op P σ d) (hp : bl'.Perm bl) (ho : OpIn bl' op')
    (hP : ∀ d' : DataMem, (∀ a, InRegions bl' a → ¬ InRegions op' a → d'.get? a = d.dmem.get? a) → P' d') :
    HeldO z bl' op' P' σ d :=
  ⟨H.df, H.hole, H.frame, H.live.trans (hp.symm.append_right _), fun b hb ↦ H.new b (hp.mem_iff.mp hb), ho, hP⟩

/-- **The runtime's precondition at a call**, RSP at the frame's base. -/
theorem HeldO.rtPre (H : HeldO z bl op P σ d) (C : z.Ok) (hr : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S) :
    RtPre z.rt Sc σ d := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  have hin : ∀ {a}, scratchRet d Sc a → ¬ z.Src a := fun ha ↦ (C.stack_byte (C.callee_stack hr hSc ha)).2.1
  refine ⟨⟨by rw [hr, h4]; omega, by rw [hr, h4]; omega, fun i hi ↦ H.kept (hin ?_)⟩, H.frame.2.1, H.apart,
    fun p hp ho ↦ hin hp (H.own ho), H.got, fun l hl i hi hp ↦ C.pre.2.2.2.2.2 l hl i hi (C.callee_stack hr hSc hp)⟩
  exact inRange_base hi

/-- **Across a call**: the blocks `gone` go, `came` come, `rest` stay, with the open ranges. -/
theorem HeldO.call {m1 : MachineData} (H : HeldO z bl op P σ m1) (C : z.Ok) (hr : rspOf m1 = z.base)
    (hSc : Sc + z.F ≤ z.S) (E : Eff z.rt Sc σ σ2 W gone came m1 d2) (hW : ∀ a, W a → z.Mine a ∨ z.Src a)
    (hp : bl.Perm (gone ++ rest)) (hp' : bl'.Perm (came ++ rest))
    (ho : ∀ a, InRegions op a → InRegions rest a)
    (hP : (∀ a, InRegions rest a → ¬ W a → d2.dmem.get? a = m1.dmem.get? a) →
      ∀ d' : DataMem, (∀ a, InRegions bl' a → ¬ InRegions op a → d'.get? a = d2.dmem.get? a) → P' d') :
    HeldO z bl' op P' σ2 d2 := by
  have htk : ∀ {a}, InRegions gone a → z.Src a := fun h ↦
    (H.block_byte ((inRegions_perm hp).mpr (inRegions_append.mpr (.inl h)))).2.2.2
  have hf := H.frame.trans E.frame
  have hsrc : ∀ {a}, z.Src a → z.σ0.own a ∨ z.Wr a ∨ InRegions z.gv a ∨ (z.m0.dmem.get? a).isNone = true := fun h ↦ by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  refine ⟨E.df, H.hole.trans E.hole, ⟨fun p hp' hm ↦ hf.1 p (fun h ↦ hp' ?_) hm, hf.2.1, hf.2.2.1,
    hf.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, hf.2.2.2.2.2⟩, ?_, fun b hb a ha ↦ ?_, ⟨fun r hr' ↦
      ⟨(H.opn.1 r hr').1, (H.opn.1 r hr').2.1, fun a ha ↦ (inRegions_perm hp').mpr (inRegions_append.mpr
        (.inr (ho a ⟨r, hr', ha⟩)))⟩, H.opn.2⟩, hP fun a ha hwa ↦ ?_⟩
  · rcases h with h | h | h
    · exact .inl h
    · exact .inr h
    · rcases htk h with h | h | h
      · exact .inl h
      · exact absurd h (not_isNone_of_isSome hm)
      · exact .inr h
  · rcases h with h | (h | h | h) | (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inl (.inl ?_))
      obtain ⟨h1, h2, h3, h4⟩ := C.stack
      rw [scratch_iff (by rw [hr, h4]; omega), hr, h4] at h
      rw [scratch_iff h1]
      omega
    · exact (hW a h).elim (fun h ↦ .inr (.inl (C.mine h).2.2.2)) hsrc
    · exact .inr (.inr (.inl h))
    · exact hsrc (htk h)
    · exact .inr (.inr (.inr h))
  · rcases hf.2.2.2.2.1 a h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact htk h
  · obtain ⟨r0, h1, h2⟩ := E.live
    have h3 : (gone ++ (rest ++ z.r0)).Perm (gone ++ r0) := by
      rw [← List.append_assoc]
      exact ((hp.symm.append_right _).trans H.live.symm).trans h1
    refine h2.trans (((List.perm_append_left_iff _).mp h3).symm.append_left came |>.trans ?_)
    rw [← List.append_assoc]
    exact hp'.symm.append_right _
  · rcases List.mem_append.mp (hp'.mem_iff.mp hb) with hb | hb
    · rcases E.new b hb a ha with h | h | h
      · exact H.own h
      · exact H.none_now h
      · exact htk h
    · exact H.new b (hp.mem_iff.mpr (List.mem_append_right _ hb)) a ha
  · obtain ⟨h1, h2, -, h4⟩ := H.block_byte ((inRegions_perm hp).mpr (inRegions_append.mpr (.inr ha)))
    refine E.frame.get_eq h2 (fun h ↦ h.elim (fun h ↦ ?_) hwa) (fun h ↦ ?_) h1
    · exact (C.stack_byte (C.callee_stack hr hSc (scratchRet_of_scratch h))).2.1 h4
    · exact live_apart H.apart (H.live.trans (hp.append_right _)) h ha

/-- **What the function did**, at its return. -/
theorem HeldO.eff (H : HeldO z bl op P σ d) (C : z.Ok)
    (hs : ∀ r, calleeSaved r = true → d.regs.get64 r = z.m0.regs.get64 r) :
    Eff z.rt z.S z.σ0 σ (InRegions z.wl) z.gv bl z.m0 d :=
  ⟨H.frame, hs, H.df, H.hole, ⟨z.r0, C.live, H.live⟩, H.new⟩

/-- Open ranges, each a part of a block: `(j, o, n)` for the bytes `o` to `o + n` of the `j`th block. -/
theorem opIn_of (h : LiveApart σ d.dmem) (hl : σ.live.Perm (bl ++ rest)) {ps : List (Nat × Nat × Nat)}
    (h1 : ∀ q ∈ ps, ∃ b, bl[q.1]? = some b ∧ q.2.1 + q.2.2 ≤ b.2 ∧ 0 < q.2.2)
    (h2 : ps.Pairwise fun q q' ↦ q.1 = q'.1 → q.2.1 + q.2.2 ≤ q'.2.1 ∨ q'.2.1 + q'.2.2 ≤ q.2.1)
    (hop : op = ps.map fun q ↦ (off (bl.getD q.1 (0, 0)).1 q.2.1, q.2.2)) : OpIn bl op := by
  subst hop
  have hm : ∀ {j : Nat} {b : Blk}, bl[j]? = some b → b ∈ σ.live := fun h ↦
    hl.mem_iff.mpr (List.mem_append_left _ (List.mem_of_getElem? h))
  have hd : ∀ {j : Nat} {b : Blk}, bl[j]? = some b → bl.getD j (0, 0) = b := fun h ↦ by
    rw [List.getD_eq_getElem?_getD, h]
    rfl
  have hn : ∀ {b : Blk} {o n : Nat}, b ∈ σ.live → o + n ≤ b.2 → 0 < n → (off b.1 o).toNat = b.1.toNat + o ∧
      b.1.toNat + b.2 < 2 ^ 64 := fun {b o n} hb h0 h1 ↦ by
    have := (h.2.2 b hb).2.2.2.2.2
    exact ⟨NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), this⟩
  refine ⟨fun r hr ↦ ?_, List.pairwise_map.mpr ((List.Pairwise.and_mem.mp h2).imp ?_)⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, hb, h3, h4⟩ := h1 q hq
    obtain ⟨h5, h6⟩ := hn (hm hb) h3 h4
    simp only [hd hb]
    refine ⟨h4, by unfold NoWrap; omega, fun a ha ↦ ⟨b, List.mem_of_getElem? hb, ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := range_offset ha
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base (by omega)
  · rintro q q' ⟨hq, hq', h3⟩
    obtain ⟨b, hb, h4, h5⟩ := h1 q hq
    obtain ⟨b', hb', h4', h5'⟩ := h1 q' hq'
    obtain ⟨h6, h7⟩ := hn (hm hb) h4 h5
    obtain ⟨h6', h7'⟩ := hn (hm hb') h4' h5'
    simp only [hd hb, hd hb']
    unfold Apart
    rw [h6, h6']
    by_cases he : q.1 = q'.1
    · rw [he, hb'] at hb
      cases hb
      have := h3 he
      omega
    · have hpw := (hl.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp h.2.1
      have hpw := (List.pairwise_append.mp hpw).1
      obtain ⟨g1, g2⟩ := List.getElem?_eq_some_iff.mp hb
      obtain ⟨g1', g2'⟩ := List.getElem?_eq_some_iff.mp hb'
      rcases Nat.lt_or_gt_of_ne he with hlt | hlt
      · have := List.pairwise_iff_getElem.mp hpw _ _ g1 g1' hlt
        rw [g2, g2'] at this
        unfold Apart at this
        omega
      · have := List.pairwise_iff_getElem.mp hpw _ _ g1' g1 hlt
        rw [g2, g2'] at this
        unfold Apart at this
        omega

end

#guard_axioms HeldO.leaf
#guard_axioms HeldO.call
#guard_axioms opIn_of

end ProverAsm.Bus.X64.LayoutOf.Fn
