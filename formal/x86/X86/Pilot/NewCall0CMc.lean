module

public import X86.Pilot.NewCall0CTr

/-!
# `New_call`: a child slot's `malloc` call

`mc_call`: from a walk's call to `malloc(n)` (the walk writing the frame away from `CB`'s words): back at the return
with `CB`, the callee-saved registers, a block of `n` bytes fresh since the head and owned (`FB`), not null, and
every frame byte above the return address's slot as at the call.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0CKit

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- A frame byte is data memory at the head. -/
theorem frame_d0 (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {q : BitVec 64}
    (h1 : (R m).toNat ≤ q.toNat) (h2 : q.toNat < (R m).toNat + 3392) : (d0.get? q).isSome :=
  STKAt.mapped_in (hpre.kMap.of_kept hB.k0) (r_in_Z hpre h1 h2)

/-- **A `malloc(n)` call** from a walk's leaf. -/
theorem mc_call {k ret : Nat} {env : Env} (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hpre : Pre m) {st st1 : MachineState} (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {n : Nat} (hn : 0 < n) (hn' : n < 2 ^ 64)
    (hrdi : reg st1.data .rdi = BitVec.ofNat 64 n)
    (hpc : Stop.Ok env k st1 (.call "malloc" ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      FB d0 st2.data.dmem (reg st2.data .rax) n → reg st2.data .rax ≠ 0 →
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
  have hst : stack < 2 ^ 64 := by omega
  have hwin : (win st1.data).toNat = (R m).toNat + 8 - stack := by
    unfold win
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
    omega
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans (hB.kp.trans hk1)
  have hW := part_ok hpre.kMap hpre.kNw hkm1 (b := win st1.data) (n := stack + 8) (by omega) (by omega)
  have hpre1 : MallocPre st1.data :=
    ⟨by rw [hsp1, hR8]; omega, hW.1, hW.2, by unfold Apart; omega, hdf1.trans (hB.cf.df.trans hpre.df)⟩
  refine call_leaf hpc hmal hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hQ
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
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
      InRange (reg st2.data .rax) n q ∨ InRange base size q ∨ InRange (win st1.data) stack q) →
      (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        (∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat) ∨
      d0.get? q = none ∨ InRange base size q ∨ (R m).toNat + 8 - stack ≤ q.toNat ∧ q.toNat < (R m).toNat + 8 :=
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
  refine cont st2 hpc2 hB2 hsv.1 ⟨hn, fN, fM, fG, fd0, hadd.1⟩ h0 (hfr.mono fun q hq => ?_)
  rcases hq with h | h | h
  · have := hnf q (hblk q h)
    omega
  · rw [inRange_iff hbn] at h
    omega
  · rw [inRange_iff (by omega), hwin] at h
    omega

end

end X86.Pilot.NewCall0CCuts
