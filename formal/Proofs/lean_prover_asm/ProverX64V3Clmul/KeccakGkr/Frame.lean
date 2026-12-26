module

public import ProverX64V3Clmul.Runtime.Common
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# What a run does to the runtime, between two states

`RtPost` relates the states at a runtime call's entry and return: the runtime's invariant, its
live blocks and GOT slots in the new memory, and where memory may have changed. A function that
calls the runtime several times, and writes its own stack between the calls, relates its entry to
each later state the same way, without the registers: `Frame rt σ σ' W G m m'` says that memory
changed only where the runtime owned it in `σ`, in `W` (the caller's writes and the calls' scratch
stacks), in `G` (the blocks given to the runtime) and where it was not data memory, and that the
runtime is in state `σ'` in `m'`.

- `Frame.of_post`: a call's `RtPost`; `Frame.of_postRel`: of a call that may release what it is given.
- `Frame.rtAt`: the runtime's state at the end, by name, so that a new clause of `Frame` changes no reader.
- `Frame.of_writes`: the caller's own writes, on the stack its runtime precondition keeps apart.
- `Frame.trans`, `Frame.mono`, `Frame.congr`: chaining, weakening, and memory equal.
- `Frame.ext`: the caller's later writes to memory the runtime does not own, none of its GOT slots.
- `Frame.get_eq`: a byte outside all of it keeps its value.
- `Frame.kept_at`, `Frame.none_at`: a byte that is neither the runtime's nor given stays data memory; a byte that is none
  at the end was none, the runtime's or given. Callers take what is kept from these two only, not from the first clause.
- `RtPre.of_frame`: the runtime's precondition at a later state, with RSP lower.
- `Frame.of_rt`: a `Frame` from its clauses, what is kept as the cuts state it (`rtRel`).
- `Frame.shrink`: a smaller gift, the rest of the old one the runtime's or no data memory at the start.
- `RtPost.of_frame_rt`: at the return of a function that only writes what it is given, its own `RtPost`, the given bytes
  still mapped; `RtPostFree.of_frame`: for a function that may release what it is given.
- `free_call_off`: a call of `free` on a live block off the stack, as a `Frame` from the call's entry.
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym.Cfg (RtPostFree freePre_live rtRel frame_keep)

@[expose] public section

/-- **A run's effect on the runtime**, from `m` in the runtime's state `σ` to `m'` in `σ'`: the
mapped bytes kept but the runtime's and `G`; the threads the same (`SameThreads`); the runtime's invariant, live blocks and GOT slots for `σ'` in `m'`; memory
changed only where `σ` owned it, in `W`, in `G` and where it was unmapped; and the runtime owns
only what it owned, what was unmapped, and `G`. -/
def Frame [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (W G : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  KeptOff (fun p ↦ σ.own p ∨ G p) m.dmem m'.dmem ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ W p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem ∧ SameThreads σ σ'

end

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' σ1 σ2 : RtState} {W W' W1 W2 G G' G1 G2 : BitVec 64 → Prop}
  {m m' m1 m2 m0 : MachineData}

omit [Kraken.Labels] in
theorem not_isNone_of_isSome {o : Option UInt8} (h : o.isSome = true) : ¬ o.isNone = true := by
  cases o <;> simp_all

omit [Kraken.Labels] in
theorem isNone_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64}
    (h : (d'.get? p).isNone = true) : (d.get? p).isNone = true := by
  cases hd : d.get? p with
  | none => rfl
  | some _ => exact absurd h (not_isNone_of_isSome (hk p (by rw [hd]; rfl)))

/-- The `RtPostRel` of a call that may release bytes of what it is given is a `Frame`, its scratch stack the writes. -/
theorem Frame.of_postRel {S : Nat} {Gr : BitVec 64 → Prop} (h : RtPostRel rt S σ σ' G Gr m m')
    (hGr : ∀ p, Gr p → G p) : Frame rt σ σ' (scratch m S) G m m' :=
  ⟨fun p hp ↦ h.1.2 p fun h' ↦ hp (h'.imp_right (hGr p)), h.inv, h.apart, h.frame, h.owns, h.got, h.threads⟩

/-- A call's `RtPost` is a `Frame`, its scratch stack the writes. -/
theorem Frame.of_post {S : Nat} (h : RtPost rt S σ σ' G m m') : Frame rt σ σ' (scratch m S) G m m' :=
  Frame.of_postRel h fun _ ↦ False.elim

/-- **A byte that is no data memory at the end** was none at the start, or was the runtime's or given. -/
theorem Frame.none_at (h : Frame rt σ σ' W G m m') {a : BitVec 64} (hn : (m'.dmem.get? a).isNone = true) :
    (σ.own a ∨ G a) ∨ (m.dmem.get? a).isNone = true := by
  refine Classical.byContradiction fun hc ↦ not_isNone_of_isSome (h.1 a (fun h' ↦ hc (.inl h')) ?_) hn
  cases hd : m.dmem.get? a with
  | none => exact absurd (.inr (by rw [hd]; rfl)) hc
  | some _ => rfl

/-- The threads after a run are the same. -/
theorem Frame.threads (h : Frame rt σ σ' W G m m') : SameThreads σ σ' := h.2.2.2.2.2.2

/-- The runtime's state at a `Frame`'s end. -/
theorem Frame.rtAt (h : Frame rt σ σ' W G m m') : RtAt rt σ' m'.dmem := ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩

/-- **The caller's own writes**, in `W` inside the stack that its runtime precondition keeps apart
from the runtime: the runtime's state is unchanged. -/
theorem Frame.of_writes {T : Nat} (h : RtPre rt T σ m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → scratchRet m T p) :
    Frame rt σ σ W (fun _ ↦ False) m m' := by
  obtain ⟨-, hinv, hla, hsc, hgs, hgo⟩ := h
  exact ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hsc p (hW p h) hp,
    LiveApart.of_kept hla hk, fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun p hp ↦ .inl hp,
    GotSlots.of_sameOutside hgs hw fun l hl i hi h ↦ hgo l hl i hi (hW _ h), rfl, rfl⟩

/-- No run: the runtime's state as the precondition has it. -/
theorem Frame.refl {T : Nat} (h : RtPre rt T σ m) : Frame rt σ σ W G m m :=
  ⟨fun _ _ h ↦ h, h.2.1, h.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h.2.2.2.2.1, rfl, rfl⟩

theorem Frame.congr (h : Frame rt σ σ' W G m m1) (hd : m2.dmem = m1.dmem) : Frame rt σ σ' W G m m2 := by
  unfold Frame at *
  rw [hd]
  exact h

theorem Frame.mono (h : Frame rt σ σ' W G m m') (hW : ∀ p, W p → W' p) (hG : ∀ p, G p → G' p) :
    Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨fun p hp ↦ hk p fun h ↦ hp (h.imp_right (hG p)), hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (hW p h))
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

/-- **Two runs in turn.** -/
theorem Frame.trans (h1 : Frame rt σ σ1 W1 G1 m m1) (h2 : Frame rt σ1 σ2 W2 G2 m1 m2) :
    Frame rt σ σ2 (fun p ↦ W1 p ∨ W2 p) (fun p ↦ G1 p ∨ G2 p) m m2 := by
  have hn1 := fun p ↦ h1.none_at (a := p)
  obtain ⟨hk1, -, -, hs1, ho1, -, ht1⟩ := h1
  obtain ⟨hk2, hinv, hla, hs2, ho2, hgs, ht2⟩ := h2
  refine ⟨fun p hp hm ↦ hk2 p (fun h ↦ ?_) (hk1 p (fun h ↦ hp (h.imp_right .inl)) hm), hinv, hla, fun p hp ↦ ?_,
    fun p hp ↦ ?_, hgs, ht1.trans ht2⟩
  · rcases h with h | h
    · rcases ho1 p h with h | h | h
      · exact hp (.inl h)
      · exact not_isNone_of_isSome hm h
      · exact hp (.inr (.inl h))
    · exact hp (.inr (.inr h))
  · refine (hs2 p fun h ↦ hp ?_).trans (hs1 p fun h ↦ hp ?_)
    · rcases h with h | h | h | h
      · rcases ho1 p h with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inl (.inr h)))
      · rcases hn1 p h with (h | h) | h
        · exact .inl h
        · exact .inr (.inr (.inl (.inl h)))
        · exact .inr (.inr (.inr h))
    · rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inr (.inr h))
  · rcases ho2 p hp with h | h | h
    · rcases ho1 p h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · rcases hn1 p h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- **The caller's writes after a run**, to memory the runtime does not own in `σ` and none of its
GOT slots: the `Frame` with those writes added, the runtime still in `σ`. -/
theorem Frame.ext {rt : Runtime} {σ0 σ : RtState} {W0 W G : BitVec 64 → Prop}
    {m0 m m' : MachineData} (hf : Frame rt σ0 σ W0 G m0 m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ0 σ (fun p ↦ W0 p ∨ W p) G m0 m' :=
  (hf.trans (G2 := fun _ ↦ False) ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hf.2.1 fun p hp ↦ hw p fun h ↦ hown p h hp,
    LiveApart.of_kept hf.2.2.1 hk, fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun _ hp ↦ .inl hp,
    GotSlots.of_sameOutside hf.2.2.2.2.2.1 hw hgot, rfl, rfl⟩).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim

/-- A mapped byte that neither the runtime owned, nor the writes, nor the gifts cover keeps its
value. -/
theorem Frame.get_eq (h : Frame rt σ σ' W G m m') {a : BitVec 64} (ho : ¬ σ.own a) (hw : ¬ W a)
    (hg : ¬ G a) (hm : (m.dmem.get? a).isSome = true) : m'.dmem.get? a = m.dmem.get? a :=
  h.2.2.2.1 a fun h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact ho h'
    · exact hw h'
    · exact hg h'
    · exact not_isNone_of_isSome hm h'

/-- **A `Frame` from its clauses**, what is kept as the cuts state it, `R` the bytes the run may have released. -/
theorem Frame.of_rt {R : BitVec 64 → Prop} (hk : KeptRel (rtRel R) m.dmem m'.dmem) (hR : ∀ p, R p → σ.own p ∨ G p)
    (hinv : rt.Inv σ' m'.dmem) (hla : LiveApart σ' m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ W p ∨ G p ∨ (m.dmem.get? p).isNone))
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) (hgot : GotSlots σ' m'.dmem)
    (hth : SameThreads σ σ') :
    Frame rt σ σ' W G m m' :=
  ⟨frame_keep hk hR, hinv, hla, hs, hown, hgot, hth⟩

/-- What a run keeps of data memory, as the cuts state it. -/
theorem Frame.keep (h : Frame rt σ σ' W G m m') : KeptRel (rtRel fun p ↦ σ.own p ∨ G p) m.dmem m'.dmem := KeptOff.rel h.1

/-- **A mapped byte that is neither the runtime's nor given stays mapped.** -/
theorem Frame.kept_at (h : Frame rt σ σ' W G m m') {a : BitVec 64} (hm : (m.dmem.get? a).isSome = true)
    (ho : ¬ σ.own a) (hg : ¬ G a) : (m'.dmem.get? a).isSome = true := h.1 a (fun h' ↦ h'.elim ho hg) hm

/-- **A smaller gift**: the bytes of `G` that are not in `G'` were the runtime's, or no data memory, at the start. -/
theorem Frame.shrink (h : Frame rt σ σ' W G m m')
    (hG : ∀ p, G p → G' p ∨ σ.own p ∨ (m.dmem.get? p).isNone) : Frame rt σ σ' W G' m m' := by
  obtain ⟨hk, hinv, hla, hs, hown, hgot, hth⟩ := h
  refine ⟨fun p hp hm ↦ hk p (fun h ↦ ?_) hm, hinv, hla, hs.mono fun p hp ↦ ?_, fun p hp ↦ ?_, hgot, hth⟩
  · rcases h with h | h
    · exact hp (.inl h)
    · rcases hG p h with h | h | h
      · exact hp (.inr h)
      · exact hp (.inl h)
      · exact not_isNone_of_isSome hm h
  · rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · rcases hG p hp with hp | hp | hp
      · exact .inr (.inr (.inl hp))
      · exact .inl hp
      · exact .inr (.inr (.inr hp))
    · exact .inr (.inr (.inr hp))
  · rcases hown p hp with hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · rcases hG p hp with hp | hp | hp
      · exact .inr (.inr hp)
      · exact .inl hp
      · exact .inr (.inl hp)

/-! ## Addresses as numbers -/

omit [Kraken.Labels] in
theorem toNat_sub_of_le {r : BitVec 64} {S : Nat} (h : S ≤ r.toNat) :
    (r - BitVec.ofNat 64 S).toNat = r.toNat - S := by
  have := r.isLt
  have hS : S % 2 ^ 64 = S := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hS]
  omega

omit [Kraken.Labels] in
theorem toNat_add_of_lt {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have hi : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hi, Nat.mod_eq_of_lt h]

omit [Kraken.Labels] in
/-- The `S + 8` bytes below `r - S` and its return address, as numbers. -/
theorem scratchRet_iff {m : MachineData} {S : Nat} (hS : S ≤ (rspOf m).toNat)
    (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) {p : BitVec 64} :
    scratchRet m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_of_le hS]; omega), toNat_sub_of_le hS]
  omega

omit [Kraken.Labels] in
/-- A byte of the stack or the return address is data memory. -/
theorem stackOk_mapped {m : MachineData} {S : Nat} (hstk : StackOk m S) {p : BitVec 64}
    (h : scratchRet m S p) : (m.dmem.get? p).isSome = true := by
  have h1 := hstk.1
  have h2 := hstk.2.1
  have hp := (scratchRet_iff h1 h2).mp h
  have := hstk.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by
    rw [BitVec.toNat_sub, toNat_sub_of_le h1]; have := p.isLt; omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [Kraken.Labels] in
/-- The stack and the return address depend on RSP alone. -/
theorem scratchRet_congr {m m' : MachineData} {S : Nat} (hr : rspOf m' = rspOf m) :
    scratchRet m' S = scratchRet m S := by
  funext p
  unfold scratchRet
  rw [hr]

omit [Kraken.Labels] in
/-- The `S` bytes below RSP, as numbers. -/
theorem scratch_iff {m : MachineData} {S : Nat} (hS : S ≤ (rspOf m).toNat) {p : BitVec 64} :
    scratch m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_of_le hS]; have := (rspOf m).isLt; omega), toNat_sub_of_le hS]
  omega

omit [Kraken.Labels] in
/-- `InRange` at an address whose number is known. -/
theorem inRange_num {a p : BitVec 64} {n A : Nat} (ha : a.toNat = A) (h : A + n ≤ 2 ^ 64) :
    InRange a n p ↔ A ≤ p.toNat ∧ p.toNat < A + n := by
  rw [inRange_iff (by omega), ha]

/-- **The runtime's precondition after a run**: at a state with `m0`'s RSP, with `S` of `m0`'s
`T` bytes of stack, where the gifts are off `m0`'s stack. -/
theorem RtPre.of_frame {T S : Nat} (h : RtPre rt T σ m0) (hf : Frame rt σ σ' W G m0 m)
    (hr : rspOf m = rspOf m0) (hS : S ≤ T) (hG : ∀ p, G p → ¬ scratchRet m0 T p) :
    RtPre rt S σ' m := by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs, -⟩ := hf
  have hin : ∀ p, scratchRet m S p → scratchRet m0 T p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 T p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hkeep : ∀ p, scratchRet m0 T p → (m.dmem.get? p).isSome = true := fun p hp ↦
    hk p (fun h ↦ h.elim (hsc p hp) fun h ↦ hG p h hp) (hmap0 p hp)
  refine ⟨⟨by rw [hr]; omega, by rw [hr]; omega, fun i hi ↦ hkeep _ ?_⟩, hinv, hla,
    fun p hp ho' ↦ ?_, hgs, fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  · rw [scratchRet_iff hT htop, hr, toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega),
      toNat_sub_of_le (by omega)]
    omega
  · have hp0 := hin p hp
    rcases ho p ho' with h | h | h
    · exact hsc p hp0 h
    · exact not_isNone_of_isSome (hmap0 p hp0) h
    · exact hG p h hp0

/-- **At the return of a function that only writes what it is given** (`G`): its `RtPost`, with the callee-saved
registers kept and every write on its scratch stack. That the bytes of `G` are still
mapped (`hGk`) the caller shows, from what it wrote there: the `Frame` lets them go. -/
theorem RtPost.of_frame_rt {S : Nat}
    (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Frame rt σ σ' W G m m') (hW : ∀ p, W p → scratch m S p)
    (hGk : ∀ p, G p → (m.dmem.get? p).isSome = true → (m'.dmem.get? p).isSome = true) : RtPost rt S σ σ' G m m' := by
  refine ⟨⟨hs, fun p hp hm ↦ ?_⟩, hf.2.1, hf.2.2.1, fun p hp ↦
    hf.2.2.2.1 p fun h ↦ hp (h.imp_right (Or.imp_left (hW p))), hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  by_cases hg : G p
  · exact hGk p hg hm
  · exact hf.kept_at hm (fun h ↦ hp (.inl h)) hg

/-- **At the return of a function that may release what it is given** (`G`, a block it drops): its `RtPostFree`, with the
callee-saved registers kept and every write on its scratch stack. -/
theorem RtPostFree.of_frame {S : Nat}
    (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Frame rt σ σ' W G m m') (hW : ∀ p, W p → scratch m S p) : RtPostFree rt S σ σ' G m m' :=
  ⟨⟨hs, hf.1⟩, hf.2.1, hf.2.2.1, fun p hp ↦
    hf.2.2.2.1 p fun h ↦ hp (h.imp_right (Or.imp_left (hW p))), hf.2.2.2.2.1, hf.2.2.2.2.2⟩

end

public section
variable {rt : Runtime} {σ : RtState}

/-- **A call of `free` on a live block off the callee's stack**: from `free`'s entry with the runtime's precondition and
the block live, `free` returns, the callee-saved registers and the direction flag kept, the block no longer live, and
its effect a `Frame` from the entry with the block given back. -/
theorem free_call_off [Host] {S n : Nat} (hfree : FreeSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "free") (hpre : RtPre rt S σ st.data)
    (hdf : st.data.df = false) (hlive : (reg st.data .rdi, n) ∈ σ.live)
    (hoff : ∀ i < n, ¬ scratchRet st.data S (reg st.data .rdi + BitVec.ofNat 64 i))
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (InRange (reg st.data .rdi) n) st.data st'.data →
      σ'.live = σ.live.erase (reg st.data .rdi, n) → HoleKept st.data st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine Eventually.bind (Spec.apply (hfree σ n) hpc ⟨freePre_live hpre hlive hoff, hdf⟩)
    fun st' ⟨h1, h2, ⟨σ', hp⟩, h4⟩ ↦ ?_
  rcases hp with ⟨⟨h0, -⟩ | ⟨-, hpost, hl⟩, hhk⟩
  · exact absurd h0 (hpre.2.2.1.2.2 _ hlive).2.2.1
  · exact cont st' σ' h1 h2 hpost.regs h4 (Frame.of_postRel hpost fun _ h ↦ h) hl hhk

end

end ProverX64V3Clmul.KeccakGkr
