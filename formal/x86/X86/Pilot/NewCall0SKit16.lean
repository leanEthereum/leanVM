module

public import X86.Pilot.NewCall0SKit9
public import X86.Pilot.NewCall0SKit15
public import X86.Pilot.NewCall0SKit2

/-!
# `__aggregate_with`'s witness task (`New_call`): a one-element vector, a block apart from pushed hints' blocks

`vat1`: the vector `[p, 1, 1]` over a fresh block of 16 bytes. `notIn_apart`: a byte of one range is not in a range
apart from it. `bsep_push`: a mapped block apart from the old blocks is apart from every block whose bytes are old
blocks' or were not data memory (`Hints::push`'s new blocks).
-/

namespace X86.Pilot.NewCall0SKit16

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0SModel
  X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit15 X86.Pilot.NewCall0Steps1
  X86.Pilot.NewCall0XKit2

@[expose] public section

/-- A byte of a range is not in a range apart from it. -/
theorem notIn_apart {a b q : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (h : InRange a n q)
    (hab : Apart a n b k) : ¬InRange b k q := fun h' => by
  rw [inRange_iff ha] at h
  rw [inRange_iff hb] at h'
  unfold Apart at hab
  omega

/-- **A mapped block apart from the old blocks** is apart from every new block whose bytes are in old blocks or were
not data memory. -/
theorem bsep_push {d : DataMem} {L L' : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hpn : NoWrap p n) (hm : Mapped d p n) (hL : ∀ x ∈ L, x.2 ≠ 0 → NoWrap x.1 x.2 ∧ Apart p n x.1 x.2)
    (hL' : ∀ x ∈ L', x.2 ≠ 0 → NoWrap x.1 x.2)
    (hnew : ∀ r ∈ L', ∀ j < r.2, InAny L (r.1 + BitVec.ofNat 64 j) ∨ d.get? (r.1 + BitVec.ofNat 64 j) = none) :
    ∀ x ∈ L', x.2 ≠ 0 → Apart p n x.1 x.2 := fun x hx hx0 => by
  have hxn := hL' x hx hx0
  have h := apart_of_notIn (Nat.pos_of_ne_zero hx0) hn hxn fun j hj hin => by
    rcases hnew x hx j hj with ⟨r, hr, hin'⟩ | h0
    · have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin'; omega
      obtain ⟨nw, ap⟩ := hL r hr hr0
      exact notIn_apart nw hpn hin' (by unfold Apart at ap ⊢; omega) hin
    · have := hm _ hin
      rw [inRange_at, h0] at this
      exact absurd this (by decide)
  unfold Apart at h ⊢
  omega

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A byte fresh since the head through a walk** writing the frame and a block it is not in. -/
theorem fresh_walk2 (hpre : Pre m) {st : MachineState} (hB : SB m i d0 st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} {p : BitVec 64} {n : Nat}
    (hf : SameOutside st.data.dmem d' fun q => WY m lim q ∨ InRange p n q) (hl : inF lim = true)
    {q : BitVec 64} (hq : d0.get? q = none) (hnp : ¬InRange p n q) : d'.get? q = st.data.dmem.get? q :=
  hf q fun h => h.elim (fun ⟨p', hp', h1, h2⟩ => by
    have := List.all_eq_true.mp hl p' hp'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    have h0 := STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre (q := q) (by omega) (by omega))
    rw [hq] at h0
    exact absurd h0 (by decide)) hnp

/-- **The registry through a walk** writing the frame and a block apart from it. -/
theorem live_walk2 (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} {p : BitVec 64} {n : Nat}
    (hf : SameOutside d d' fun q => WY m lim q ∨ InRange p n q) (hl : inF lim = true) (hpn : NoWrap p n)
    (hrg : Apart p n base size) : live d' = live d :=
  live_congr fun j hj => hf _ fun h => h.elim (fun ⟨p', hp', h1, h2⟩ => by
    have := List.all_eq_true.mp hl p' hp'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl)
    (NewCall0SKit2.not_in_of_apart base_nw hpn (by unfold Apart at hrg ⊢; omega) hj)

/-- **A one-element vector** at `v` over a fresh block of 16 bytes. -/
theorem vat1 {d : DataMem} {v p : BitVec 64} (hb : Fresh0 d0 d p 16) (hv : Mapped d0 v 24)
    (hc : word d v = BitVec.ofNat 64 1) (hp : word d (v + BitVec.ofNat 64 8) = p)
    (hl : word d (v + BitVec.ofNat 64 16) = BitVec.ofNat 64 1) :
    VAt d0 d v [word128 d (p + BitVec.ofNat 64 0)] := by
  obtain ⟨hp0, fb⟩ := hb
  have hcap : capAt d v = 1 := by unfold capAt; rw [hc]; rfl
  have hptr : ptrAt d v = p := hp
  have hlen : lenAt d v = 1 := by unfold lenAt; rw [hl]; rfl
  refine ⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; decide, fun _ => ?_⟩, ?_, fun _ => ?_⟩
  · rw [hptr, hcap]
    exact ⟨hp0, fb.lv, fb.map, fb.nw, fb.rg, apart_fresh fb.pos (by decide) fb.nw fb.fresh hv⟩
  · rw [vecV, hptr, hlen]
    rfl
  · rw [hptr, hcap]
    exact fb

end

end X86.Pilot.NewCall0SKit16
