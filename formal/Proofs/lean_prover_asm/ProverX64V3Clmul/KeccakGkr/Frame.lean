module

public import ProverX64V3Clmul.Runtime.Common

/-!
# What a run does to the runtime, between two states

`RtPost` relates the states at a runtime call's entry and return: the runtime's invariant, its
live blocks and GOT slots in the new memory, and where memory may have changed. A function that
calls the runtime several times, and writes its own stack between the calls, relates its entry to
each later state the same way, without the registers: `Frame rt σ σ' W G m m'` says that memory
changed only where the runtime owned it in `σ`, in `W` (the caller's writes and the calls' scratch
stacks), in `G` (the blocks given to the runtime) and where it was not data memory, and that the
runtime is in state `σ'` in `m'`.

- `Frame.of_post`: a call's `RtPost`.
- `Frame.of_writes`: the caller's own writes, on the stack its runtime precondition keeps apart.
- `Frame.trans`, `Frame.mono`, `Frame.congr`: chaining, weakening, and memory equal.
- `Frame.get_eq`: a byte outside all of it keeps its value.
- `RtPre.of_frame`: the runtime's precondition at a later state, with RSP lower.
- `RtPost.of_frame`: at the function's return, its own `RtPost`.
- `free_call`: a call of `free` on a live block, as a `Frame` from the call's entry.
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- **A run's effect on the runtime**, from `m` in the runtime's state `σ` to `m'` in `σ'`: the
mapped bytes kept; the runtime's invariant, live blocks and GOT slots for `σ'` in `m'`; memory
changed only where `σ` owned it, in `W`, in `G` and where it was unmapped; and the runtime owns
only what it owned, what was unmapped, and `G`. -/
def Frame [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (W G : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  Kept m.dmem m'.dmem ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ W p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem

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

/-- A call's `RtPost` is a `Frame`, its scratch stack the writes. -/
theorem Frame.of_post {S : Nat} (h : RtPost rt S σ σ' G m m') : Frame rt σ σ' (scratch m S) G m m' :=
  ⟨h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **The caller's own writes**, in `W` inside the stack that its runtime precondition keeps apart
from the runtime: the runtime's state is unchanged. -/
theorem Frame.of_writes {T : Nat} (h : RtPre rt T σ m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → scratchRet m T p) :
    Frame rt σ σ W (fun _ ↦ False) m m' := by
  obtain ⟨-, hinv, hla, hsc, hgs, hgo⟩ := h
  exact ⟨hk, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hsc p (hW p h) hp,
    LiveApart.of_kept hla hk, fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun p hp ↦ .inl hp,
    GotSlots.of_sameOutside hgs hw fun l hl i hi h ↦ hgo l hl i hi (hW _ h)⟩

/-- No run: the runtime's state as the precondition has it. -/
theorem Frame.refl {T : Nat} (h : RtPre rt T σ m) : Frame rt σ σ W G m m :=
  ⟨fun _ h ↦ h, h.2.1, h.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h.2.2.2.2.1⟩

theorem Frame.congr (h : Frame rt σ σ' W G m m1) (hd : m2.dmem = m1.dmem) : Frame rt σ σ' W G m m2 := by
  unfold Frame at *
  rw [hd]
  exact h

theorem Frame.mono (h : Frame rt σ σ' W G m m') (hW : ∀ p, W p → W' p) (hG : ∀ p, G p → G' p) :
    Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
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
  obtain ⟨hk1, -, -, hs1, ho1, -⟩ := h1
  obtain ⟨hk2, hinv, hla, hs2, ho2, hgs⟩ := h2
  refine ⟨fun p hp ↦ hk2 p (hk1 p hp), hinv, hla, fun p hp ↦ ?_, fun p hp ↦ ?_, hgs⟩
  · refine (hs2 p fun h ↦ hp ?_).trans (hs1 p fun h ↦ hp ?_)
    · rcases h with h | h | h | h
      · rcases ho1 p h with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (.inl h)))
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inl (.inr h)))
      · exact .inr (.inr (.inr (isNone_of_kept hk1 h)))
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
    · exact .inr (.inl (isNone_of_kept hk1 h))
    · exact .inr (.inr (.inr h))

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
  obtain ⟨hk, hinv, hla, -, ho, hgs⟩ := hf
  have hin : ∀ p, scratchRet m S p → scratchRet m0 T p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
    rw [scratchRet_iff hT htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 T p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨by rw [hr]; omega, by rw [hr]; omega, fun i hi ↦ hk _ (hmap0 _ ?_)⟩, hinv, hla,
    fun p hp ho' ↦ ?_, hgs, fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  · rw [scratchRet_iff hT htop, hr, toNat_add_of_lt (by rw [toNat_sub_of_le (by omega)]; omega),
      toNat_sub_of_le (by omega)]
    omega
  · have hp0 := hin p hp
    rcases ho p ho' with h | h | h
    · exact hsc p hp0 h
    · exact not_isNone_of_isSome (hmap0 p hp0) h
    · exact hG p h hp0

/-- **At the function's return**: its `RtPost`, with the callee-saved registers kept and every write
on its scratch stack. -/
theorem RtPost.of_frame {S : Nat}
    (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Frame rt σ σ' W G m m') (hW : ∀ p, W p → scratch m S p) : RtPost rt S σ σ' G m m' :=
  ⟨⟨hs, hf.1⟩, hf.2.1, hf.2.2.1, fun p hp ↦ hf.2.2.2.1 p fun h ↦ hp (by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (hW p h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))), hf.2.2.2.2.1, hf.2.2.2.2.2⟩

end

public section
variable {rt : Runtime} {σ : RtState}

/-- **A call of `free` on a live block**: from `free`'s entry with the runtime's precondition and
the block live, `free` returns, the callee-saved registers and the direction flag kept, the block
no longer live, and its effect a `Frame` from the entry with the block given back. -/
theorem free_call [Host] {S n : Nat} (hfree : FreeSpec rt S) {st : MachineState}
    {R : MachineState → Prop} (hpc : st.pc = Kraken.label! "free") (hpre : RtPre rt S σ st.data)
    (hdf : st.data.df = false) (hlive : (reg st.data .rdi, n) ∈ σ.live)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      Saved st.data st'.data → st'.data.df = false →
      Frame rt σ σ' (scratch st.data S) (InRange (reg st.data .rdi) n) st.data st'.data →
      σ'.live = σ.live.erase (reg st.data .rdi, n) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hbm, hbw, hb0⟩ := hpre.2.2.1.2.2 _ hlive
  refine Eventually.bind (Spec.apply (hfree σ n) hpc ⟨⟨hpre, .inr ⟨hlive, hbm, hbw⟩⟩, hdf⟩)
    fun st' ⟨h1, h2, ⟨σ', hp⟩, h4⟩ ↦ ?_
  rcases hp with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd h0 hb0.1
  · exact cont st' σ' h1 h2 hpost.1 h4 (Frame.of_post hpost) hl

end

end ProverX64V3Clmul.KeccakGkr
