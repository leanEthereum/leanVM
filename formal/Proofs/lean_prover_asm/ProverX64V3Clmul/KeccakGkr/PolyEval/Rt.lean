module

public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# A function's effect on the runtime, extended step by step

`PolyEval::new` keeps, from its entry `m0` to each later state, a `Frame` whose gifts are empty:
its own writes on the stack, the runtime calls' effects, and its writes into heap blocks it holds.

- `Frame.ext`: writes that the runtime does not own and that miss its GOT slots, at the end of a
  `Frame`.
- `Frame.not_own`: a byte of the entry's stack (`scratchRet`) is not the runtime's later.
- `RtPre.at_frame`: the runtime's precondition at a later state with a lower RSP.
- `Frame.drop_w`: writes to bytes that were the runtime's or unmapped at the entry need not be
  named.
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

variable [Kraken.Labels] {rt : Runtime} {σ σc : RtState} {W W' G : BitVec 64 → Prop}
  {m0 d d' : MachineData}

/-- **Writes at the end of a run**: bytes the runtime does not own, none of its GOT slots. -/
theorem Frame.ext (hf : Frame rt σ σc W G m0 d) (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem W') (hown : ∀ p, W' p → ¬ σc.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W' (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σc (fun p ↦ W p ∨ W' p) G m0 d' := by
  obtain ⟨hk0, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p hp ↦ hk p (hk0 p hp), rt.inv_frame σc _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    LiveApart.of_kept hla hk, fun p hp ↦ ?_, ho, GotSlots.of_sameOutside hgs hw hgot⟩
  refine (hw p fun h ↦ hp (.inr (.inl (.inr h)))).trans (hs p fun h ↦ hp ?_)
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The entry's stack is not the runtime's** at a later state, where the gifts miss it. -/
theorem Frame.not_own {T : Nat} (h0 : RtPre rt T σ m0) (hf : Frame rt σ σc W G m0 d)
    (hG : ∀ p, G p → ¬ scratchRet m0 T p) {p : BitVec 64} (hp : scratchRet m0 T p) :
    ¬ σc.own p := fun ho ↦ by
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsc, -, -⟩ := h0
  rcases hf.2.2.2.2.1 p ho with h | h | h
  · exact hsc p hp h
  · unfold scratchRet InRange at hp
    have := hmap _ hp
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact not_isNone_of_isSome this h
  · exact hG p h hp

/-- A live block of the runtime's state is not the runtime's, nor in a GOT slot. -/
theorem Frame.live_off (hf : Frame rt σ σc W G m0 d) {b : BitVec 64 × Nat} (hb : b ∈ σc.live)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ σc.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨hm, hnw, -, -⟩ := hf.2.2.1.2.2 b hb
  have hpi : p = b.1 + BitVec.ofNat 64 (p - b.1).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨fun ho ↦ hf.2.2.1.1 b hb _ hp (hpi ▸ ho), fun l hl i hi he ↦ ?_⟩
  exact hf.2.2.2.2.2.2.1 b hb l hl i hi (he ▸ hp)

omit [Kraken.Labels] in
theorem mod_sub_add {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
  rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- **The runtime's precondition at a later state**, `j` bytes lower on the stack, with `S` of the
entry's `S + j`, where the gifts miss the entry's stack. -/
theorem RtPre.at_frame {S j : Nat} (h0 : RtPre rt (S + j) σ m0) (hf : Frame rt σ σc W G m0 d)
    (hG : ∀ p, G p → ¬ scratchRet m0 (S + j) p) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 j) :
    RtPre rt S σc d := by
  have hT := h0.1.1
  have htop := h0.1.2.1
  have hj : (rspOf d).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  have hin : ∀ p, scratchRet d S p → scratchRet m0 (S + j) p := fun p hp ↦ by
    rw [scratchRet_iff (by omega) (by omega)] at hp
    rw [scratchRet_iff hT htop]
    omega
  refine ⟨⟨by omega, by omega, fun i hi ↦ hf.1 _ ?_⟩, hf.2.1, hf.2.2.1,
    fun p hp ↦ Frame.not_own h0 hf hG (hin p hp), hf.2.2.2.2.2,
    fun l hl i hi hp ↦ h0.2.2.2.2.2 l hl i hi (hin _ hp)⟩
  have := h0.1.2.2 i (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 (S + j) + BitVec.ofNat 64 i =
    rspOf d - BitVec.ofNat 64 S + BitVec.ofNat 64 i by
      rw [hr]
      have hi' := hi
      clear hf hG hin this hj hr h0
      generalize rspOf m0 = r at *
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := r.isLt
      rw [Nat.mod_eq_of_lt (show S + j < 2 ^ 64 by omega), mod_sub_add (by omega) this,
        Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show r.toNat - (S + j) + i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), mod_sub_add (by omega) this,
        Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega), mod_sub_add (by omega) (by omega),
        Nat.mod_eq_of_lt (show r.toNat - j - S + i < 2 ^ 64 by omega)]
      omega] at this

/-- Writes to bytes that were the runtime's or unmapped at the entry need not be named. -/
theorem Frame.drop_w (hf : Frame rt σ σc (fun p ↦ W p ∨ W' p) G m0 d)
    (h : ∀ p, W' p → σ.own p ∨ (m0.dmem.get? p).isNone) : Frame rt σ σc W G m0 d := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, ho, hgs⟩
  rcases h' with h' | (h' | h') | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · rcases h p h' with h'' | h''
    · exact .inl h''
    · exact .inr (.inr (.inr h''))
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))

/-- Gifts that were the runtime's or unmapped at the entry need not be named. -/
theorem Frame.drop_g (hf : Frame rt σ σc W G m0 d)
    (h : ∀ p, G p → σ.own p ∨ (m0.dmem.get? p).isNone) : Frame rt σ σc W (fun _ ↦ False) m0 d := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases h p h' with h'' | h''
      · exact .inl h''
      · exact .inr (.inr (.inr h''))
    · exact .inr (.inr (.inr h'))
  · rcases ho p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases h p h' with h'' | h''
      · exact .inl h''
      · exact .inr (.inl h'')

/-- `RtPre` with less stack. -/
theorem RtPre.mono {S S' : Nat} {m : MachineData} (h : RtPre rt S σ m) (hle : S' ≤ S) :
    RtPre rt S' σ m := by
  obtain ⟨hs, hinv, hla, hsc, hgs, hgo⟩ := h
  have hin : ∀ p, scratchRet m S' p → scratchRet m S p := fun p hp ↦ by
    rw [scratchRet_iff (by have := hs.1; omega) hs.2.1] at hp
    rw [scratchRet_iff hs.1 hs.2.1]
    omega
  exact ⟨StackOk.mono hs hle, hinv, hla, fun p hp ↦ hsc p (hin p hp), hgs,
    fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩

end

end ProverX64V3Clmul.KeccakGkr
