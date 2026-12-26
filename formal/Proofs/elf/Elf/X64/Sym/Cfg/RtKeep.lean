module

public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtPost
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# What a function that calls the runtime keeps

The C library may unmap its own pages, and `free` and `realloc` the block they are given. So a function
that calls the runtime states its cuts (`At2`'s last argument) and its calls (`CallEff`'s) with
`rtRel R`: it has kept the data memory of its entry outside `R`, the runtime's memory at the entry
(with a block it gives back, that too).

The body of `rtRel` is not exported; proofs use this file's lemmas.

- `KeptRel.getRt`, `KeptRel.isNoneRt`: a byte outside `R` is still data memory; a byte that is none was
  none before or lies in `R`.
- `RtPost.keep`, `RtPostRel.keepFree`, `.keepGive`: the memory that a call keeps (its other clauses: `RtPost.lean`).
  `rtPost_saved`, `rtPostFree_saved`, `dispatch_saved`: the first clause of the function's own postcondition.
  `freePre_live`: what `free` asks.
- `CallEff.of_rt`, `.of_rt_free`, `.of_rt_give`, `.of_rt_in`, `.of_rt_mix`: a call into the runtime as a `CallEff`;
  `fresh2_rt`: the block it handed out.
-/

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

public section

/-- The last argument of `At2` and `CallEff` for a function whose runtime calls may unmap bytes of `R`
only. Its body is not exported (see the file's header). -/
def rtRel (R : BitVec 64 → Prop) : Option (BitVec 64 → Prop) := some R

theorem rtRel_cases : (∀ R, rtRel R = none) ∨ ∀ R, rtRel R = some R := .inr fun _ => rfl

section
variable {R Rel : BitVec 64 → Prop} {d d' : DataMem} {p : BitVec 64}

/-- A byte outside `R` is still data memory. -/
theorem _root_.NativeRustcX64.KeptRel.getRt (h : KeptRel (rtRel R) d d') (hR : ¬R p) (hp : (d.get? p).isSome) : (d'.get? p).isSome := by
  refine h.get (fun R' hR' => ?_) hp
  rcases rtRel_cases with hc | hc <;> rw [hc] at hR'
  · cases hR'
  · cases hR'
    exact hR

/-- What is not data memory any more lies in `R`, or was none before. -/
theorem _root_.NativeRustcX64.KeptRel.isNoneRt (h : KeptRel (rtRel R) d d') (hn : (d'.get? p).isNone) :
    R p ∨ (d.get? p).isNone := by
  rcases h.isNone hn with ⟨R', hR', hp⟩ | h
  · rcases rtRel_cases with hc | hc <;> rw [hc] at hR'
    · cases hR'
    · cases hR'
      exact .inl hp
  · exact .inr h

/-- The callee-saved registers of a `SavedRel`. -/
theorem _root_.NativeRustcX64.SavedRel.regs {rel : Option (BitVec 64 → Prop)} {m m' : MachineData} (h : SavedRel rel m m') :
    ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r := by
  cases rel <;> exact h.1

/-- The data memory that a `SavedRel` keeps. -/
theorem _root_.NativeRustcX64.SavedRel.kept {rel : Option (BitVec 64 → Prop)} {m m' : MachineData} (h : SavedRel rel m m') :
    KeptRel rel m.dmem m'.dmem := by
  cases rel <;> exact h.2

/-- What keeps all data memory keeps it but for what a run may release. -/
theorem _root_.NativeRustcX64.Saved.toRel {rel : Option (BitVec 64 → Prop)} {m m' : MachineData} (h : Saved m m') :
    SavedRel rel m m' :=
  .of h.1 (Kept.toRel h.2)

/-- The live blocks stay mapped: none of their bytes is the runtime's. -/
theorem _root_.ProverAsm.Runtime.LiveApart.kept_rt {σ : RtState} (h : LiveApart σ d)
    (hk : KeptRel (rtRel σ.own) d d') : LiveApart σ d' :=
  ⟨h.1, h.2.1, fun b hb => ⟨fun i hi => hk.getRt (h.1 b hb i hi) ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

/-- What a call releases, inside the bytes its caller may release. -/
theorem _root_.NativeRustcX64.KeptRel.map_rt {f : (BitVec 64 → Prop) → BitVec 64 → Prop} (h : KeptRel (rtRel R) d d')
    (hf : ∀ a, R a → f Rel a) : KeptRel ((rtRel Rel).map f) d d' := by
  rcases rtRel_cases with hc | hc <;> rw [hc] at h ⊢
  · exact h
  · exact fun p hp => h p fun h' => hp (hf p h')

/-- The bytes that a function may have released, widened. -/
theorem _root_.NativeRustcX64.KeptRel.mono_rt (h : KeptRel (rtRel R) d d') (hR : ∀ a, R a → Rel a) : KeptRel (rtRel Rel) d d' := by
  rcases rtRel_cases with hc | hc <;> rw [hc] at h ⊢
  · exact h
  · exact fun p hp => h p fun h' => hp (hR p h')

/-- What a function was given and has not released: bytes of `R` that are data memory at the end (`hs`, from
what the function knows there) need not be among those it may have released. -/
theorem _root_.NativeRustcX64.KeptRel.shrink_rt (h : KeptRel (rtRel R) d d')
    (hs : ∀ a, R a → Rel a ∨ ((d.get? a).isSome → (d'.get? a).isSome)) : KeptRel (rtRel Rel) d d' := by
  rcases rtRel_cases with hc | hc <;> rw [hc] at h ⊢
  · exact h
  · intro p hp hm
    refine Classical.byContradiction fun hn => hn (h p (fun hr => ?_) hm)
    exact (hs p hr).elim hp fun h' => hn (h' hm)

/-- The same, as the statements have it. -/
theorem _root_.NativeRustcX64.KeptRel.off (h : KeptRel (rtRel R) d d') : KeptOff R d d' :=
  fun _ hR hp => h.getRt hR hp

/-- What the pool's threads leave after a dispatch has returned. -/
theorem _root_.ProverAsm.Runtime.Late.keep [Kraken.Labels] {rt : Runtime} {T : Nat} {wp : BitVec 64} {tbs : Nat → BitVec 64}
    {σ σ' : RtState} (h : Late rt T wp tbs σ d σ' d') : KeptRel (rtRel σ.own) d d' := h.kept

/-- Two runs in turn: what the second releases, the caller may release or it was no data memory at the start. -/
theorem _root_.NativeRustcX64.KeptRel.trans_rt {O : BitVec 64 → Prop} {d'' : DataMem} (h : KeptRel (rtRel R) d d')
    (h' : KeptRel (rtRel O) d' d'') (hR : ∀ a, R a → Rel a) (hO : ∀ a, O a → Rel a ∨ (d.get? a).isNone) :
    KeptRel (rtRel Rel) d d'' := by
  rcases rtRel_cases with hc | hc <;> rw [hc] at h h' ⊢
  · exact fun p hp => h' p (h p hp)
  · intro p hp hs
    refine h' p (fun ho => ?_) (h p (fun hr => hp (hR p hr)) hs)
    rcases hO p ho with h1 | h1
    · exact hp h1
    · rw [Option.isNone_iff_eq_none.mp h1] at hs
      cases hs

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}

/-- Data memory across a call that releases none of what it is given. -/
theorem _root_.ProverAsm.Runtime.RtPost.keep (h : RtPost rt S σ σ' G m m') :
    KeptRel (rtRel σ.own) m.dmem m'.dmem := fun p hp => h.1.2 p fun h => h.elim hp False.elim

/-- The return of a call that may release what it is given (`free`, `realloc`, a function that drops its
argument). -/
abbrev RtPostFree (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  RtPostRel rt S σ σ' G G m m'

/-- Data memory across such a call. -/
theorem _root_.ProverAsm.Runtime.RtPostRel.keepFree (h : RtPostFree rt S σ σ' G m m') :
    KeptRel (rtRel fun p => σ.own p ∨ G p) m.dmem m'.dmem := h.1.2

/-- A call that releases nothing it is given, with a larger gift. -/
theorem _root_.ProverAsm.Runtime.RtPost.mono_rt {G' : BitVec 64 → Prop} (h : RtPost rt S σ σ' G m m')
    (hG : ∀ a, G a → G' a) : RtPost rt S σ σ' G' m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h' => h'.imp_right (Or.imp_right (Or.imp_left (hG a))),
    fun a h' => (h.2.2.2.2.1 a h').imp_right (Or.imp_right (hG a)), h.2.2.2.2.2⟩

/-- A call that may release what it is given (`free`, `realloc`), with a larger gift. -/
theorem RtPostFree.mono_rt {G' : BitVec 64 → Prop} (h : RtPostFree rt S σ σ' G m m')
    (hG : ∀ a, G a → G' a) : RtPostFree rt S σ σ' G' m m' :=
  ⟨⟨h.1.1, fun a ha => h.1.2 a fun h' => ha (h'.imp_right (hG a))⟩, h.2.1, h.2.2.1,
    h.2.2.2.1.mono fun a h' => h'.imp_right (Or.imp_right (Or.imp_left (hG a))),
    fun a h' => (h.2.2.2.2.1 a h').imp_right (Or.imp_right (hG a)), h.2.2.2.2.2⟩

/-- A call that is given `G` and may release only the bytes `Gr` of it: `grow_one` writes the header and may release the
old block. -/
abbrev RtPostGive (rt : Runtime) (S : Nat) (σ σ' : RtState) (G Gr : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  RtPostRel rt S σ σ' G Gr m m'

/-- What such a call keeps. -/
theorem _root_.ProverAsm.Runtime.RtPostRel.keepGive {Gr : BitVec 64 → Prop} (h : RtPostGive rt S σ σ' G Gr m m') :
    KeptRel (rtRel fun p => σ.own p ∨ Gr p) m.dmem m'.dmem := h.1.2

/-- The same by the abbreviation's name, for a post taken by its type. -/
theorem RtPostGive.keepGive {Gr : BitVec 64 → Prop} (h : RtPostGive rt S σ σ' G Gr m m') :
    KeptRel (rtRel fun p => σ.own p ∨ Gr p) m.dmem m'.dmem := h.1.2

/-- A call's postcondition as one that may release `Gr`. -/
theorem _root_.ProverAsm.Runtime.RtPost.give (Gr : BitVec 64 → Prop) (h : RtPost rt S σ σ' G m m') :
    RtPostGive rt S σ σ' G Gr m m' :=
  ⟨⟨h.1.1, fun a ha => h.1.2 a fun h' => ha (h'.imp_right False.elim)⟩, h.2⟩

/-- A call that releases nothing it is given, as one that may. -/
theorem _root_.ProverAsm.Runtime.RtPost.toFree (h : RtPost rt S σ σ' G m m') : RtPostFree rt S σ σ' G m m' := h.give G

omit [Kraken.Labels] in
/-- The first clause of a function's `RtPost`, from its exit (`At2.exit`). -/
theorem rtPost_saved {R : BitVec 64 → Prop} (h : SavedRel (rtRel R) m m') (hR : ∀ p, R p → σ.own p) :
    SavedOff (fun p => σ.own p ∨ False) m m' := ⟨h.regs, fun p hp => h.kept.off p fun hr => hp (.inl (hR p hr))⟩

omit [Kraken.Labels] in
/-- The first clause of a function's `RtPostFree`, from its exit: it may have released what it was given. -/
theorem rtPostFree_saved {R : BitVec 64 → Prop} (h : SavedRel (rtRel R) m m') (hR : ∀ p, R p → σ.own p ∨ G p) :
    SavedOff (fun p => σ.own p ∨ G p) m m' := ⟨h.regs, fun p hp => h.kept.off p fun hr => hp (hR p hr)⟩

omit [Kraken.Labels] in
/-- The clause of a dispatching function's return on what it keeps (`DispatchPostAt`, `DrainPost`), from its exit. -/
theorem dispatch_saved {T : Nat} {lines : Nat → BitVec 64 × Nat} {R : BitVec 64 → Prop}
    (h : SavedRel (rtRel R) m m') (hR : ∀ p, R p → RtMem σ T lines m.dmem p) :
    SavedOff (RtMem σ T lines m.dmem) m m' := ⟨h.regs, fun p hp => h.kept.off p fun hr => hp (hR p hr)⟩

omit [Kraken.Labels] in
/-- What a contract's return says it keeps, as `rtRel` states it: `R` the bytes that the contract lets it release. -/
theorem _root_.NativeRustcX64.SavedRel.of_contract {R : BitVec 64 → Prop} (h : SavedOff R m m') :
    SavedRel (rtRel R) m m' := h

omit [Kraken.Labels] in
/-- The clause of any function's return on what it keeps, from its exit: `K` the bytes that its contract lets it
release (the runtime's memory, the workers' old lines, the blocks it was given: `FreesPost`). -/
theorem saved_rt {R : BitVec 64 → Prop} (K : BitVec 64 → Prop) (h : SavedRel (rtRel R) m m')
    (hR : ∀ p, R p → K p) : SavedOff K m m' := ⟨h.regs, fun p hp => h.kept.off p fun hr => hp (hR p hr)⟩

omit [Kraken.Labels] in
/-- What a contract keeps, as the cuts state it. -/
theorem _root_.ProverAsm.Runtime.KeptOff.rel {R : BitVec 64 → Prop} {d d' : DataMem} (h : KeptOff R d d') :
    KeptRel (rtRel R) d d' := h

omit [Kraken.Labels] in
/-- What a callee releases, as `CallEff` states it. -/
theorem _root_.ProverAsm.Runtime.KeptOff.map_rt {f : (BitVec 64 → Prop) → BitVec 64 → Prop} {R Rel : BitVec 64 → Prop}
    {d d' : DataMem} (h : KeptOff R d d') (hf : ∀ p, R p → f Rel p) : KeptRel ((rtRel Rel).map f) d d' :=
  h.rel.map_rt hf

omit [Kraken.Labels] in
/-- A byte of a range, by its offset. -/
theorem _root_.NativeRustcX64.inRange_lt {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

omit [Kraken.Labels] in
/-- The clause of a `Frame` on what it keeps: the runtime's bytes and the given ones may be gone. -/
theorem frame_keep {R : BitVec 64 → Prop} (h : KeptRel (rtRel R) m.dmem m'.dmem)
    (hR : ∀ p, R p → σ.own p ∨ G p) : KeptOff (fun p => σ.own p ∨ G p) m.dmem m'.dmem :=
  fun p hp => h.off p fun hr => hp (hR p hr)

/-- `free`'s precondition for a live block off the callee's stack. -/
theorem freePre_live {n : Nat} (h : RtPre rt S σ m) (hl : (m.regs.get64 .rdi, n) ∈ σ.live)
    (hoff : ∀ i < n, ¬scratchRet m S (m.regs.get64 .rdi + BitVec.ofNat 64 i)) : FreePre rt S σ n m :=
  ⟨h, .inr ⟨hl, (h.2.2.1.2.2 _ hl).1, (h.2.2.1.2.2 _ hl).2.1, hoff⟩⟩

end

/-! ## Two calls in turn -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ1 σ2 : RtState} {G G' : BitVec 64 → Prop}
  {m0 m1 m2 : MachineData}

omit [Kraken.Labels] in
/-- The scratch stack of a call from the same RSP with no more stack. -/
theorem scratch_of_le (hrsp : rspOf m1 = rspOf m0) (hS : S' ≤ S) (hS0 : S ≤ (rspOf m0).toNat) {a : BitVec 64}
    (h : scratch m1 S' a) : scratch m0 S a := by
  unfold scratch InRange at h ⊢
  rw [hrsp] at h
  have e : a - (rspOf m0 - BitVec.ofNat 64 S) =
      (a - (rspOf m0 - BitVec.ofNat 64 S')) + BitVec.ofNat 64 (S - S') := by
    bv_omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **Two calls in turn that release nothing they are given**, the second with RSP where the first began, no
more stack, and its gift in the first's; the runtime keeps none of the first's gift (`hng`, `NoGift`). -/
theorem _root_.ProverAsm.Runtime.RtPost.trans_rt (h1 : RtPost rt S σ0 σ1 G m0 m1)
    (h2 : RtPost rt S' σ1 σ2 G' m1 m2) (hrsp : rspOf m1 = rspOf m0) (hS : S' ≤ S)
    (hG : ∀ a, G' a → G a) (hS0 : S ≤ (rspOf m0).toNat)
    (hng : ∀ a, σ1.own a → σ0.own a ∨ (m0.dmem.get? a).isNone) : RtPost rt S σ0 σ2 G m0 m2 := by
  have hn : ∀ a, (m1.dmem.get? a).isNone → σ0.own a ∨ (m0.dmem.get? a).isNone := fun a h => h1.keep.isNoneRt h
  refine ⟨rtPost_saved (SavedRel.of (fun r hr => (h2.regs r hr).trans (h1.regs r hr))
      (h1.keep.trans_rt h2.keep (fun _ h => h) hng)) fun _ h => h, h2.inv, h2.apart,
    (h1.frame.trans h2.frame).mono fun a h => ?_, fun a h => ?_, h2.got,
    h2.threads.1.trans h1.threads.1, h2.threads.2.trans h1.threads.2⟩
  · rcases h with h | h | h | h | h
    · exact h
    · exact (hng a h).imp_right fun h => .inr (.inr h)
    · exact .inr (.inl (scratch_of_le hrsp hS hS0 h))
    · exact .inr (.inr (.inl (hG a h)))
    · exact (hn a h).imp_right fun h => .inr (.inr h)
  · rcases h2.owns a h with h | h | h
    · exact (hng a h).imp_right .inl
    · exact (hn a h).imp_right .inl
    · exact .inr (.inr (hG a h))

/-- **Two calls in turn that may release what they are given**, the second's gift in the first's. -/
theorem RtPostFree.trans_rt (h1 : RtPostFree rt S σ0 σ1 G m0 m1) (h2 : RtPostFree rt S' σ1 σ2 G' m1 m2)
    (hrsp : rspOf m1 = rspOf m0) (hS : S' ≤ S) (hG : ∀ a, G' a → G a) (hS0 : S ≤ (rspOf m0).toNat) :
    RtPostFree rt S σ0 σ2 G m0 m2 := by
  have hn : ∀ a, (m1.dmem.get? a).isNone → (σ0.own a ∨ G a) ∨ (m0.dmem.get? a).isNone :=
    fun a h => h1.keepFree.isNoneRt h
  have ho : ∀ a, σ1.own a → (σ0.own a ∨ G a) ∨ (m0.dmem.get? a).isNone := fun a h => by
    rcases h1.owns a h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  refine ⟨rtPostFree_saved (SavedRel.of (fun r hr => (h2.regs r hr).trans (h1.regs r hr))
      (h1.keepFree.trans_rt h2.keepFree (fun _ h => h) fun a h => h.elim (ho a) fun h => .inl (.inr (hG a h))))
      fun _ h => h, h2.inv, h2.apart, (h1.frame.trans h2.frame).mono fun a h => ?_, fun a h => ?_, h2.got,
    h2.threads.1.trans h1.threads.1, h2.threads.2.trans h1.threads.2⟩
  · rcases h with h | h | h | h | h
    · exact h
    · rcases ho a h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · exact .inr (.inl (scratch_of_le hrsp hS hS0 h))
    · exact .inr (.inr (.inl (hG a h)))
    · rcases hn a h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  · rcases h2.owns a h with h | h | h
    · rcases ho a h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rcases hn a h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · exact .inr (.inr (hG a h))

end

/-! ## Calls -/

section
variable {S : Nat} {σ σ' : RtState} {G Gx Rel : BitVec 64 → Prop} {d1 d2 m0 : MachineData} {E : Env}
  {Out : BitVec 64 → Prop} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}

/-- What is not data memory at a call was not at the entry, or lies in the outer memory. -/
theorem out_or_unm (hk0 : KeptRel (rtRel Rel) m0.dmem d1.dmem) (hR : ∀ a, Rel a → Out a ∨ Unm m0 a)
    {a : BitVec 64} (h : (d1.dmem.get? a).isNone) : Out a ∨ Unm m0 a :=
  (hk0.isNoneRt h).elim (hR a) .inr

section
variable [Kraken.Labels] {rt : Runtime}

/-- **A call into the runtime is a `CallEff`.** `Rel` is what the function's calls may release: the
runtime's memory lies in it or was not data memory at the entry (`hown`), and it lies in the outer
memory (`hR`), as do the scratch stack (`hscr`) and the gift (`hG`). The caller's regions are data memory
before the call and apart from the runtime's memory, the scratch stack and the gift (`hmapped`, `happ`). -/
theorem CallEff.of_rt (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : KeptRel (rtRel Rel) m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Rel a ∨ Unm m0 a) (hR : ∀ a, Rel a → Out a ∨ Unm m0 a)
    (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a) (hG : ∀ a, G a → Out a ∨ Unm m0 a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i) ∨
        G (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ G a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel Rel) where
  frame := hpost.frame.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact (hown a h).elim (hR a) .inr
    · exact hscr a h
    · exact hG a h
    · exact out_or_unm hk0 hR h
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr (.inl h))
    · exact happ r b n hr i hi (.inr (.inr h))
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keep.map_rt (f := fun R a =>
    (σ.own a ∨ scratch d1 S a ∨ G a ∨ (d1.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a))
    fun a h => ⟨.inl h, hown a h⟩
  saved := hpost.regs

/-- **A call that may release its gift** (`free`, `realloc`): `CallEff.of_rt`, the gift too in `Rel` or
not data memory at the entry (`hG`). -/
theorem CallEff.of_rt_free (hpost : RtPostFree rt S σ σ' G d1 d2) (hk0 : KeptRel (rtRel Rel) m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Rel a ∨ Unm m0 a) (hR : ∀ a, Rel a → Out a ∨ Unm m0 a)
    (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a) (hG : ∀ a, G a → Rel a ∨ Unm m0 a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i) ∨
        G (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ G a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel Rel) where
  frame := hpost.frame.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact (hown a h).elim (hR a) .inr
    · exact hscr a h
    · exact (hG a h).elim (hR a) .inr
    · exact out_or_unm hk0 hR h
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr (.inl h))
    · exact happ r b n hr i hi (.inr (.inr h))
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keepFree.map_rt (f := fun R a =>
    (σ.own a ∨ scratch d1 S a ∨ G a ∨ (d1.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a))
    fun a h => h.elim (fun h => ⟨.inl h, hown a h⟩) fun h => ⟨.inr (.inr (.inl h)), hG a h⟩
  saved := hpost.regs

/-- **A call whose gift is partly the caller's**: the gift lies in the callee's ranges `clim` of the
caller's regions or in `Gx`, which lies in the outer memory and is apart from the caller's regions. -/
theorem CallEff.of_rt_mix (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : KeptRel (rtRel Rel) m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Rel a ∨ Unm m0 a) (hR : ∀ a, Rel a → Out a ∨ Unm m0 a)
    (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a) (hG : ∀ a, G a → InLim E clim a ∨ Gx a)
    (hGx : ∀ a, Gx a → Out a ∨ Unm m0 a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i) ∨
        Gx (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ Gx a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel Rel) where
  frame := hpost.frame.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases hG a h with h | h
      · exact .inl h
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  rc a h := by
    rcases h with h | h | h | h
    · exact (hown a h).elim (hR a) .inr
    · exact hscr a h
    · exact hGx a h
    · exact out_or_unm hk0 hR h
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr (.inl h))
    · exact happ r b n hr i hi (.inr (.inr h))
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keep.map_rt (f := fun R a =>
    (σ.own a ∨ scratch d1 S a ∨ Gx a ∨ (d1.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a))
    fun a h => ⟨.inl h, hown a h⟩
  saved := hpost.regs

/-- `CallEff.of_rt_mix` for a call that may release the bytes `Gr` of its gift (`RtPostGive`), all of them in `Gx`. -/
theorem CallEff.of_rt_give {Gr : BitVec 64 → Prop} (hpost : RtPostGive rt S σ σ' G Gr d1 d2) (hk0 : KeptRel (rtRel Rel) m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Rel a ∨ Unm m0 a) (hR : ∀ a, Rel a → Out a ∨ Unm m0 a)
    (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a) (hG : ∀ a, G a → InLim E clim a ∨ Gx a)
    (hGx : ∀ a, Gx a → Out a ∨ Unm m0 a) (hGr : ∀ a, Gr a → Gx a ∧ (Rel a ∨ Unm m0 a))
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i) ∨
        Gx (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ Gx a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel Rel) where
  frame := hpost.frame.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases hG a h with h | h
      · exact .inl h
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  rc a h := by
    rcases h with h | h | h | h
    · exact (hown a h).elim (hR a) .inr
    · exact hscr a h
    · exact hGx a h
    · exact out_or_unm hk0 hR h
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr (.inl h))
    · exact happ r b n hr i hi (.inr (.inr h))
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keepGive.map_rt (f := fun R a =>
    (σ.own a ∨ scratch d1 S a ∨ Gx a ∨ (d1.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a))
    fun a h => h.elim (fun h => ⟨.inl h, hown a h⟩) fun h => ⟨.inr (.inr (.inl (hGr a h).1)), (hGr a h).2⟩
  saved := hpost.regs

/-- **A call whose gift is the caller's** (a result in the caller's frame): the gift lies in the callee's
ranges `clim` of the caller's regions. -/
theorem CallEff.of_rt_in (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : KeptRel (rtRel Rel) m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Rel a ∨ Unm m0 a) (hR : ∀ a, Rel a → Out a ∨ Unm m0 a)
    (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a) (hG : ∀ a, G a → InLim E clim a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim (fun a => σ.own a ∨ scratch d1 S a ∨ (d1.dmem.get? a).isNone) d1 d2
      (rtRel Rel) where
  frame := hpost.frame.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hG a h)
    · exact .inr (.inl (.inr (.inr h)))
  rc a h := by
    rcases h with h | h | h
    · exact (hown a h).elim (hR a) .inr
    · exact hscr a h
    · exact out_or_unm hk0 hR h
  apart r b n hr i hi h := by
    rcases h with h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr h)
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keep.map_rt (f := fun R a =>
    (σ.own a ∨ scratch d1 S a ∨ (d1.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a))
    fun a h => ⟨.inl h, hown a h⟩
  saved := hpost.regs

end

/-- **The block a call handed out** is the new born region of the cut after the call (`B`'s region `p`,
the only new one): the runtime handed it out as `Handed` says, and `B`'s other regions are data memory
before the call and not the runtime's. -/
theorem fresh2_rt (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born)
    (hk0 : KeptRel (rtRel Rel) m0.dmem d1.dmem) (hown : ∀ a, σ.own a → Rel a ∨ Unm m0 a)
    (hR : ∀ a, Rel a → Out a ∨ Unm m0 a) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g')[p]? = some (b, n)) (hn : 0 < n)
    (hH : Handed S σ σ' (fun _ ↦ False) d1 d2 b n)
    (hreg : ∀ (r2 : Nat) (b2 : BitVec 64) (n2 : Nat), r2 ≠ p →
      (B.regions g')[r2]? = some (b2, n2) →
      0 < n2 ∧ Mapped d1.dmem b2 n2 ∧ ∀ j < n2, ¬σ.own (b2 + BitVec.ofNat 64 j)) :
    Fresh2 m0 d2 Out B g' p := by
  refine fresh2_new hlen hborn hb hH.1 hH.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) (fun i hi => ?_)
  · obtain ⟨hn2, hmap2, hnotown⟩ := hreg r2 b2 n2 hne hb2
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    rcases (hH.2.2 i hi).1 with h | h | h
    · rw [hj'] at h
      exact hnotown j hj h
    · have := hmap2 j hj
      rw [← hj', Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact h
  · rcases (hH.2.2 i hi).1 with h | h | h
    · exact ((hown _ h).elim (hR _) .inr).imp_right Option.isNone_iff_eq_none.mp
    · exact (out_or_unm hk0 hR h).imp_right Option.isNone_iff_eq_none.mp
    · exact h.elim

end

end

end NativeRustcX64.Sym.Cfg
