module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Contract
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
import Elf.X64.Sym.Cfg.RtPost

/-!
# `powers`' call, as a runtime `Frame`

`PolyEval::new` calls `powers` and keeps, from its entry, a `Frame` of the run's effect on the
runtime. `PowersPost` states the run's effect by the states of its `malloc` call; `powers_frame`
turns it into a `Frame` from `powers`' entry: writes on `powers`' scratch stack, at `out`, and in
memory that was the runtime's or unmapped at the entry (`Fresh`: the buffer `malloc` handed out).

- `Fresh`: the bytes a run may hand out, the runtime's or not data memory at the entry.
- `Frame.of_same`: writes the runtime does not own, off its GOT slots, from a state where the
  runtime is in place (`RtAt`).
- `inRange_eq`, `Mapped.of_inRange`: a byte of a range as an offset into it.
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers

@[expose] public section

/-- The byte `p` was the runtime's in `σ` or not data memory in `m`: what an allocation from `m`
on may hand out. -/
def Fresh (σ : RtState) (m : MachineData) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone

end

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W : BitVec 64 → Prop} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A byte of a range is the range's base plus its offset. -/
theorem inRange_eq {a p : BitVec 64} {n : Nat} (_h : InRange a n p) :
    p = a + BitVec.ofNat 64 (p - a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- A byte of a mapped range is mapped. -/
theorem Mapped.of_inRange {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome = true := by
  rw [inRange_eq hp]
  exact h _ hp

/-- **Writes the runtime does not own**, off its GOT slots: the runtime's state unchanged. -/
theorem Frame.of_same (h : RtAt rt σ m.dmem) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W (fun _ ↦ False) m m' :=
  ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ h.1 fun p hp ↦ hw p fun h' ↦ hown p h' hp, LiveApart.of_kept h.2.1 hk,
    fun p hp ↦ hw p fun h' ↦ hp (.inr (.inl h')), fun _ hp ↦ .inl hp,
    GotSlots.of_sameOutside h.2.2 hw hgot, rfl, rfl⟩

omit [Kraken.Labels] in
/-- `powers`' frame is in its call's stack. -/
theorem powersFrame_scratchRet {S : Nat} (hs : StackOk m (S + powersFrame)) {p : BitVec 64}
    (hp : InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame p) :
    scratchRet m (S + powersFrame) p := by
  have h1 := hs.1
  have h2 := hs.2.1
  unfold powersFrame at *
  rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hp
  rw [scratchRet_iff h1 h2]
  omega

omit [Kraken.Labels] in
/-- `powers`' frame is in its scratch stack. -/
theorem powersFrame_scratch {S : Nat} (hs : StackOk m (S + powersFrame)) {p : BitVec 64}
    (hp : InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame p) :
    scratch m (S + powersFrame) p := by
  have h1 := hs.1
  unfold powersFrame at *
  rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hp
  rw [scratch_iff h1]
  omega

/-- **`powers`' run as a `Frame`** from its entry: writes on its scratch stack, at `out` and in
`Fresh` memory; `out` holds `(n, buf, n)` and the elements are at `buf`; for `n > 0` the buffer is
`Fresh` and now live. -/
theorem powers_frame {S : Nat} {x : ProverAsm.FieldE.F192} (hpre : PowersPre rt S σ x m)
    (hpost : PowersPost rt S σ x m m') :
    ∃ (σ' : RtState) (buf : BitVec 64),
      Frame rt σ σ' (fun p ↦ scratch m (S + powersFrame) p ∨ InRange (reg m .rdi) 24 p ∨
        Fresh σ m p) (fun _ ↦ False) m m' ∧
      KeccakF.WordAt m'.dmem (reg m .rdi) (reg m .rdx) ∧
      KeccakF.WordAt m'.dmem (reg m .rdi + 8#64) buf ∧
      KeccakF.WordAt m'.dmem (reg m .rdi + 16#64) (reg m .rdx) ∧
      (∀ j < (reg m .rdx).toNat, ∃ e : ProverAsm.FieldE.F192,
        F192At m'.dmem (buf + BitVec.ofNat 64 (24 * j)) e ∧ e.toE = x.toE ^ j) ∧
      (((reg m .rdx).toNat = 0 ∧ buf = 8#64 ∧ σ'.live = σ.live) ∨
        (0 < (reg m .rdx).toNat ∧ σ'.live = (buf, 24 * (reg m .rdx).toNat) :: σ.live ∧
          ∀ i < 24 * (reg m .rdx).toNat, Fresh σ m (buf + BitVec.ofNat 64 i))) := by
  obtain ⟨hsv, -, buf, h0, h8, h16, hel, hc⟩ := hpost
  have hst := hpre.rt.1
  have hrt : RtAt rt σ m.dmem := ⟨hpre.rt.2.1, hpre.rt.2.2.1, hpre.rt.2.2.2.2.1⟩
  -- `powers`' frame and `out`: mapped, not the runtime's, off its GOT slots.
  have hfr_map : ∀ p, InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame p →
      (m.dmem.get? p).isSome = true := fun p hp ↦ by
    have := powersFrame_scratchRet hst hp
    unfold scratchRet at this
    exact Mapped.of_inRange hst.2.2 this
  have hfr_own : ∀ p, InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame p → ¬ σ.own p :=
    fun p hp ↦ hpre.rt.2.2.2.1 p (powersFrame_scratchRet hst hp)
  have hfr_got : ∀ l ∈ runtimeSyms, ∀ i < 8,
      ¬ InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hp ↦ hpre.rt.2.2.2.2.2 l hl i hi (powersFrame_scratchRet hst hp)
  have hout_map : ∀ p, InRange (reg m .rdi) 24 p → (m.dmem.get? p).isSome = true :=
    fun p hp ↦ Mapped.of_inRange hpre.out.1 hp
  have hout_own : ∀ p, InRange (reg m .rdi) 24 p → ¬ σ.own p := fun p hp ↦ by
    rw [inRange_eq hp]
    exact hpre.out.2.2.2 _ hp
  have hout_got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (reg m .rdi) 24 (gotAddr l + BitVec.ofNat 64 i) :=
    hpre.outGot
  rcases hc with ⟨hn, hb, hso⟩ | ⟨hn, hbne, m1, m2, σ2, -, hr1, hso1, hk1, hal, hk2, hso2⟩
  · -- `n = 0`: writes in the frame and at `out` only.
    have hk : Kept m.dmem m'.dmem := fun p hp ↦ by
      by_cases hw : InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame p ∨ InRange (reg m .rdi) 24 p
      · exact hsv.kept.getRt (hw.elim (hfr_own p) (hout_own p)) hp
      · rw [hso p hw]
        exact hp
    refine ⟨σ, buf, (Frame.of_same hrt hk hso
      (fun p hp ↦ hp.elim (hfr_own p) (hout_own p))
      fun l hl i hi hp ↦ hp.elim (hfr_got l hl i hi) (hout_got l hl i hi)).mono
      (fun p hp ↦ hp.elim (fun h ↦ .inl (powersFrame_scratch hst h)) (fun h ↦ .inr (.inl h)))
      (fun _ h ↦ h), h0, h8, h16, hel, .inl ⟨hn, hb, rfl⟩⟩
  · -- `n > 0`: the frame, `malloc`, then the frame, `out` and the buffer.
    obtain ⟨hpost, hal'⟩ := hal
    rcases hal' with ⟨hb0, -⟩ | ⟨-, hhd, -, hlive⟩
    · exact absurd hb0 hbne
    set n := (reg m .rdx).toNat
    have hbuf_own : ∀ p, InRange buf (24 * n) p → ¬ σ2.own p := fun p hp ↦ by
      rw [inRange_eq hp]
      exact (hhd.2.2 _ hp).2.1
    have hbuf_fresh : ∀ i < 24 * n, Fresh σ m (buf + BitVec.ofNat 64 i) := fun i hi ↦ by
      rcases (hhd.2.2 i hi).1 with h | h | h
      · exact .inl h
      · exact .inr (isNone_of_kept hk1 h)
      · exact h.elim
    -- The frame's writes before `malloc`.
    have f1 : Frame rt σ σ (InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame)
        (fun _ ↦ False) m m1 :=
      Frame.of_same hrt hk1 hso1 hfr_own hfr_got
    -- `malloc`.
    have f2 : Frame rt σ σ2 (scratch m1 S) (fun _ ↦ False) m1 m2 := Frame.of_post hpost
    -- What the runtime owns after `malloc` among the frame and `out`: nothing.
    have hown2 : ∀ p, (m.dmem.get? p).isSome = true → ¬ σ.own p → ¬ σ2.own p := fun p hm hn ho ↦ by
      rcases hpost.2.2.2.2.1 p ho with h | h | h
      · exact hn h
      · exact not_isNone_of_isSome (hk1 p hm) h
      · exact h
    have f3 : Frame rt σ2 σ2 (fun p ↦ InRange (rspOf m - BitVec.ofNat 64 powersFrame) powersFrame p ∨
        InRange (reg m .rdi) 24 p ∨ InRange buf (24 * n) p) (fun _ ↦ False) m2 m' :=
      Frame.of_same hpost.rtAt hk2 hso2
        (fun p hp ↦ by
          rcases hp with hp | hp | hp
          · exact hown2 p (hfr_map p hp) (hfr_own p hp)
          · exact hown2 p (hout_map p hp) (hout_own p hp)
          · exact hbuf_own p hp)
        fun l hl i hi hp ↦ by
          rcases hp with hp | hp | hp
          · exact hfr_got l hl i hi hp
          · exact hout_got l hl i hi hp
          · exact hpost.got.2.1 _ (hlive ▸ List.mem_cons_self) l hl i hi hp
    have hS1 : ∀ p, scratch m1 S p → scratch m (S + powersFrame) p := fun p hp ↦ by
      have h1 := hst.1
      have e : (rspOf m1).toNat = (rspOf m).toNat - powersFrame := by
        rw [hr1, toNat_sub_of_le (by unfold powersFrame at *; omega)]
      rw [scratch_iff (by rw [e]; omega), e] at hp
      rw [scratch_iff h1]
      unfold powersFrame at *
      omega
    refine ⟨σ2, buf, ((f1.trans f2).trans f3).mono (fun p hp ↦ ?_) (fun _ h ↦ by simp at h),
      h0, h8, h16, hel, .inr ⟨hn, hlive, hbuf_fresh⟩⟩
    rcases hp with (hp | hp) | hp | hp | hp
    · exact .inl (powersFrame_scratch hst hp)
    · exact .inl (hS1 p hp)
    · exact .inl (powersFrame_scratch hst hp)
    · exact .inr (.inl hp)
    · rw [inRange_eq hp]
      exact .inr (.inr (hbuf_fresh _ hp))
