module

public import X86.Pilot.NewCall0CFc
public import X86.Pilot.RustAllocNN

/-!
# `New_call`: a child slot's `__rust_alloc` call

`ra_call`: as `mc_call`, for `__rust_alloc(n, 8)` (its window `stack + 32` bytes below the return address's slot),
also with the exact frame, the block fresh at the call and every other block's size kept. `blk_ra`: a block fresh
since the head through such a call: kept, its bytes kept, apart from the new block.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0CKit

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `__rust_alloc(n, 8)` call** from a walk's leaf. -/
theorem ra_call {k ret : Nat} {env : Env} {l : Label}
    (hra : Spec (Labels.label l) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hpre : Pre m) {st st1 : MachineState} (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {n : Nat} (hn : 0 < n) (hn' : n < 2 ^ 64)
    (hrdi : reg st1.data .rdi = BitVec.ofNat 64 n) (hrsi : reg st1.data .rsi = BitVec.ofNat 64 8)
    (hpc : Stop.Ok env k st1 (.call l ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      FB d0 st2.data.dmem (reg st2.data .rax) n → reg st2.data .rax ≠ 0 →
      (∀ j < n, st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 j) = none) →
      (∀ q, q ≠ reg st2.data .rax → live st2.data.dmem q = live st1.data.dmem q) →
      Kept st1.data.dmem st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (reg st2.data .rax) n q ∨ InRange base size q ∨
        (R m).toNat + 8 - (stack + 32) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => q.toNat < (R m).toNat + 8 ∨ (R m).toNat + 3392 ≤ q.toNat) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hst : stack + 32 < 2 ^ 64 := by omega
  have hwin : (RustAlloc.W st1.data).toNat = (R m).toNat + 8 - (stack + 32) := by
    unfold RustAlloc.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
    omega
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans (hB.kp.trans hk1)
  have hW := part_ok hpre.kMap hpre.kNw hkm1 (b := RustAlloc.W st1.data) (n := stack + 40) (by omega) (by omega)
  have hpre1 : RustAlloc.Pre st1.data :=
    ⟨by rw [RustAlloc.alignOf, hrsi]; rfl, by rw [hsp1, hR8]; omega, hW.1, hW.2, by unfold Apart; omega,
      hdf1.trans (hB.cf.df.trans hpre.df)⟩
  refine call_leaf hpc hra hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hQ
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  simp only [RustAlloc.sizeOf] at hF hadd hfr
  rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn'] at hF hadd hfr
  obtain ⟨fN, fNone, fM, fG⟩ := hF
  have fd0 : ∀ j < n, d0.get? (reg st2.data .rax + BitVec.ofNat 64 j) = none := fun j hj => by
    have h1 := fNone j hj
    cases e : d0.get? (reg st2.data .rax + BitVec.ofNat 64 j) with
    | none => rfl
    | some v =>
      have := hB.kp.trans hk1 _ (by rw [e]; rfl)
      rw [h1] at this
      exact absurd this (by decide)
  have hblk : ∀ q : BitVec 64, InRange (reg st2.data .rax) n q → d0.get? q = none := fun q hq => by
    have e := inRange_at (reg st2.data .rax) q
    unfold InRange at hq
    rw [← e]
    exact fd0 _ hq
  have hwalk : ∀ q : BitVec 64, (∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
      (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat := fun q ⟨p, hp, h1, h2⟩ => by
    obtain ⟨-, a2, a3⟩ := hl' p hp
    exact ⟨by omega, by omega, fun o ho => by have := a3 o ho; omega⟩
  have hY : ∀ q : BitVec 64, ((∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) ∨
      InRange (reg st2.data .rax) n q ∨ InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q) →
      (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        (∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat) ∨
      d0.get? q = none ∨ InRange base size q ∨ (R m).toNat + 8 - (stack + 32) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8 :=
    fun q h => by
      rcases h with h | h | h | h
      · exact .inl (hwalk q h)
      · exact .inr (.inl (hblk q h))
      · exact .inr (.inr (.inl h))
      · rw [inRange_iff (by omega), hwin] at h
        exact .inr (.inr (.inr (by omega)))
  have hf2 := hf1.trans hfr
  have hnf : ∀ q : BitVec 64, d0.get? q = none → q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    refine Classical.byContradiction fun hc => ?_
    have := frame_d0 hpre hB (q := q) (by omega) (by omega)
    rw [hq] at this
    exact absurd this (by decide)
  have hB2 : CB m i d0 st2 := by
    refine cb_move hpre hB hf2 (fun q hq => ?_) (fun q hq o ho => ?_) (hB.kp.trans (hk1.trans hsv.2.1))
      (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) fun q hq => ?_
    · rcases hY q hq with h | h | h | h
      · exact .inl (r_in_Z hpre h.1 h.2.1)
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl (by rw [inRange_iff g4]; omega_only [h, g0, g2, g3, g4, hK])
    · rcases hY q hq with h | h | h | h
      · exact h.2.2 o ho
      · have := hnf q h
        have : o ≤ 3384 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        omega
      · rw [inRange_iff hbn] at h
        have : o ≤ 3384 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        omega
      · have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        omega
    · have hne : q ≠ reg st2.data .rax := fun e => by
        have := fd0 0 hn
        rw [BitVec.add_zero, ← e] at this
        rw [this] at hq
        exact absurd hq (by decide)
      rw [hadd.2 q hne]
      exact congrFun (live_congr fun j hj => hf1 _ fun hw => by
        have := (hwalk _ hw)
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega) q
  refine cont st2 hpc2 hB2 hsv.1 ⟨hn, fN, fM, fG, fd0, hadd.1⟩ h0 fNone hadd.2 hsv.2.1 (hfr.mono fun q hq => ?_)
    (hfr.mono fun q hq => ?_)
  · rcases hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rw [inRange_iff (by omega), hwin] at h
      exact .inr (.inr (by omega))
  rcases hq with h | h | h
  · have := hnf q (hblk q h)
    omega
  · rw [inRange_iff hbn] at h
    omega
  · rw [inRange_iff (by omega), hwin] at h
    omega

omit [XHostV] in
/-- **A block fresh since the head through `__rust_alloc`**: kept, its bytes kept, apart from the new block. -/
theorem blk_ra (hpre : Pre m) {st1 st2 : MachineState} (hk0 : Kept m.dmem d0) {p : BitVec 64} {n' : Nat}
    (hFB : FB d0 st1.data.dmem p n') {a : BitVec 64} {n : Nat} (hn : 0 < n) (hna : NoWrap a n)
    (hfa : ∀ j < n, st1.data.dmem.get? (a + BitVec.ofNat 64 j) = none)
    (hlv : ∀ q, q ≠ a → live st2.data.dmem q = live st1.data.dmem q)
    (hf : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange a n q ∨ InRange base size q ∨
      (R m).toNat + 8 - (stack + 32) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8))
    (hk : Kept st1.data.dmem st2.data.dmem) :
    FB d0 st2.data.dmem p n' ∧ (∀ q, InRange p n' q → st2.data.dmem.get? q = st1.data.dmem.get? q) ∧
      Apart p n' a n := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hap : Apart a n p n' := apart_fresh hn hFB.pos hna hfa hFB.map
  have hap' := hap
  unfold Apart at hap'
  have hnw := hFB.nw
  unfold NoWrap at hnw
  have hrg := hFB.rg
  unfold Apart at hrg
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hna' := hna
  unfold NoWrap at hna'
  have hne : p ≠ a := fun e => by
    have h1 := hfa 0 hn
    have h2 := hFB.map 0 hFB.pos
    rw [BitVec.add_zero] at h1 h2
    rw [e, h1] at h2
    exact absurd h2 (by decide)
  refine ⟨hFB.keep hk (hlv p hne), fun q hq => hf q fun hw => ?_, by unfold Apart; omega⟩
  rw [inRange_iff hnw] at hq
  rcases hw with hw | hw | hw
  · rw [inRange_iff hna'] at hw
    omega
  · rw [inRange_iff hbn] at hw
    omega
  · have hz : (d0.get? q).isSome := STKAt.mapped_in (hpre.kMap.of_kept hk0) (by
      rw [inRange_iff g4]
      omega_only [hw, g0, g2, g3, g4, hK])
    have h0 := fresh_at hFB.fresh (by rw [inRange_iff hnw]; exact hq)
    rw [h0] at hz
    exact absurd hz (by decide)

end

end X86.Pilot.NewCall0CCuts
