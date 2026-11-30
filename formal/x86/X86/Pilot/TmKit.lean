module

public import X86.Pilot.TmMso

/-!
# `Try_map`: a walk's writes in the frame

`Inv.walk`: through a walk whose writes are in the frame below the return address, off the caller's words and the
earlier layouts' slots, `Inv` holds and every byte outside the frame is as it was.
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- The frame below the return address. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop := (B m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 208

theorem fr_inW {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : Fr m q) : InRange (W m) (stack + 376) q := by
  have hBW := B_W hpre
  exact (inW hpre (by omega)).mpr (by unfold Fr at h; omega_only [h, hBW])

/-- A byte of the frame is not new. -/
theorem fr_old {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64} (h : Fr m q) :
    (d.get? q).isSome :=
  frame_map hpre hk ⟨h.1, by unfold Fr at h; omega⟩

/-- **Through a walk** writing in the frame (region 0) below the return address, off the caller's words and the
first `i` slots. -/
theorem Inv.walk [Labels] {m d : MachineData} {i : Nat} (hpre : Pre m) (hi : i ≤ 3) (hI : Inv m i d)
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) (hww : writesWithin S lim = true) (hr : R[0]? = some (B m, 216))
    (hl : lim.all (fun p => p.1 == 0) = true) (hav : wordsAvoid (ws m) 0 216 lim = true)
    (hs : lim.all (fun p => decide (p.2.2 ≤ 208) && (decide (p.2.2 ≤ 64) || decide (64 + 32 * i ≤ p.2.1))) = true) :
    Inv m i st.data ∧ SameOutside d.dmem st.data.dmem
      (fun q => Fr m q ∧ ∀ t < i, ∀ j < 32, q ≠ slot m t + BitVec.ofNat 64 j) := by
  have hf := frR hm hwf hww hr hl
  have hk := hm.kept hwf
  have hP : ∀ p ∈ lim, p.2.2 ≤ 208 ∧ (p.2.2 ≤ 64 ∨ 64 + 32 * i ≤ p.2.1) := fun p hp => by
    have := List.all_eq_true.mp hs p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  have hBW := B_W hpre
  have hfr : ∀ q, (∃ p ∈ lim, (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2) → Fr m q :=
    fun q ⟨p, hp, h1, h2⟩ => ⟨by omega, by have := (hP p hp).1; omega⟩
  have hns : ∀ q, (∃ p ∈ lim, (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2) →
      ∀ t < i, ∀ j < 32, q ≠ slot m t + BitVec.ofNat 64 j := fun q ⟨p, hp, h1, h2⟩ t ht j hj he => by
    subst he
    have e := ws_nat hpre (o := 64 + 32 * t) (j := j) (by omega)
    simp only [slot] at h1 h2
    rw [e] at h1 h2
    rcases (hP p hp).2 with h | h <;> omega
  refine ⟨hI.keep (CallFrame.walk1 hI.cf hm hwf hww hr hav hl) hf (fun q h => .inl (fr_inW hpre (hfr q h)))
    (fun t ht j hj h => hns _ h t ht j hj rfl) (fun t ht hn j hj h => ?_) hk,
    hf.mono fun q h => ⟨hfr q h, hns q h⟩⟩
  exact (hI.lay t ht).blk_notW hpre hn hj (Nat.le_refl _)
      ((inW_mono hpre (by omega) (fr_inW hpre (hfr _ h))))

/-- The registry is outside the frame. -/
theorem fr_live {m : MachineData} (hpre : Pre m) {d d' : DataMem} {P : BitVec 64 → Prop}
    (hf : SameOutside d d' (fun q => Fr m q ∧ P q)) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun j hj h => by
    obtain ⟨-, -, -, w0, wG, b0, -, -, -, -, -, -⟩ := geo hpre
    have hBW := B_W hpre
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [b0, hj])
    have h1 := h.1
    unfold Fr at h1
    rw [e] at h1
    omega_only [h1, hBW, w0, wG, hj]

/-- A new byte is outside the frame. -/
theorem fr_new {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : m.dmem.get? q = none) : ¬Fr m q := fun h => by
  have := fr_old hpre (Kept.refl _) h
  rw [hq] at this
  exact absurd this (by decide)

/-- **A temporary through a walk** writing in the frame off the slots. -/
theorem Tmp.walk {m : MachineData} (hpre : Pre m) {i : Nat} {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : Tmp m i d p n) (hf : SameOutside d d' (fun q => Fr m q ∧ ∀ t < i, ∀ j < 32, q ≠ slot m t + BitVec.ofNat 64 j))
    (hk : Kept d d') : Tmp m i d' p n :=
  h.keep hf (fun t ht j hj hx => hx.2 t ht j hj rfl) hk (fr_live hpre hf p)

/-- A temporary's word through a walk writing in the frame. -/
theorem Tmp.word_fr {m : MachineData} (hpre : Pre m) {i : Nat} {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : Tmp m i d p n) {P : BitVec 64 → Prop} (hf : SameOutside d d' (fun q => Fr m q ∧ P q)) {o : Nat}
    (ho : o + 8 ≤ 8 * n) : word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => fr_new hpre (by rw [← add_ofNat_add]; exact h.fresh _ (by omega)) hx.1

end

end X86.Pilot.TryMap
