module

public import X86.Pilot.NewCall0XKit
public import X86.Pilot.STKAt
public import X86.Pilot.RustAllocNN

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's allocations

The child arm's allocation lemmas (`NewCall0CMc`, `NewCall0CRa`, `NewCall0CFc`) again over `XB` (the leanXMSS arm's
frame) for `CB`: `mc_call`, `ra_call` (a walk's call to `malloc(n)` or `__rust_alloc(n, a)`, back with `XB`, the
callee-saved registers, a block of `n` bytes fresh since the head and owned, not null), `blk_ra` (a block fresh since
the head through such a call), `fc_call` (a walk's `free(p)` of such a block), `fbKeep`, `fresh_out`, `xb_fresh` (a
change inside such a block).
-/

namespace X86.Pilot.NewCall0XChAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XCuts

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- What `free(p)` of a live block `n` leaves, null or not. -/
theorem free_post' {m1 m2 : MachineData} {n : Nat} (hl : live m1.dmem (reg m1 .rdi) = some n)
    (hQ : FreePost m1 m2) :
    SameOutside m1.dmem m2.dmem (fun q => InRange (reg m1 .rdi) n q ∨ InRange base size q ∨
      InRange (win m1) stack q) ∧ (∀ r, calleeSaved r = true → reg m2 r = reg m1 r) ∧
    (∀ q, ¬InRange (reg m1 .rdi) n q → (m1.dmem.get? q).isSome → (m2.dmem.get? q).isSome) ∧ m2.df = m1.df ∧
    ∀ q, q ≠ reg m1 .rdi → live m2.dmem q = live m1.dmem q := by
  by_cases h0 : reg m1 .rdi = 0
  · obtain ⟨hs, hf, hc, hk, hdf⟩ := hQ.1 h0
    exact ⟨hf.mono fun q hq => hq.elim (fun h => h.elim) .inr, hc, fun q _ => hk q (fun h => h), hdf,
      fun q _ => hs q⟩
  · obtain ⟨-, -, hlv, hf, hc, hk, hdf⟩ := hQ.2 n hl h0
    exact ⟨hf, hc, hk, hdf, hlv⟩

omit [XHostV] in
/-- **A block through a change missing it**: still fresh since the head, mapped, its size kept. -/
theorem fbKeep {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : FB d0 d p n)
    (hk : Kept d d') (hlv : live d' p = live d p) : FB d0 d' p n :=
  ⟨h.pos, h.nw, h.map.of_kept hk, h.rg, h.fresh, hlv.trans h.lv⟩

omit [XHostV] in
/-- A frame byte is data memory at the head. -/
theorem frame_d0x (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {q : BitVec 64}
    (h1 : (R m).toNat ≤ q.toNat) (h2 : q.toNat < (R m).toNat + 3392) : (d0.get? q).isSome :=
  STKAt.mapped_in (hpre.kMap.of_kept hB.k0) (r_in_Z hpre h1 h2)

/-- **A `malloc(n)` call** from a walk's leaf. -/
theorem mc_call {k ret : Nat} {env : Env} (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hpre : Pre m) {st st1 : MachineState} (hB : XB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {n : Nat} (hn : 0 < n) (hn' : n < 2 ^ 64)
    (hrdi : reg st1.data .rdi = BitVec.ofNat 64 n)
    (hpc : Stop.Ok env k st1 (.call "malloc" ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      FB d0 st2.data.dmem (reg st2.data .rax) n → reg st2.data .rax ≠ 0 →
      (∀ j < n, st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 j) = none) →
      (∀ q, q ≠ reg st2.data .rax → live st2.data.dmem q = live st1.data.dmem q) →
      Kept st1.data.dmem st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (reg st2.data .rax) n q ∨ InRange base size q ∨
        (R m).toNat + 8 - stack ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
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
    have := frame_d0x hpre hB (q := q) (by omega) (by omega)
    rw [hq] at this
    exact absurd this (by decide)
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB hf2 (fun q hq => ?_) (fun q hq o ho => ?_) (hB.kp.trans (hk1.trans hsv.2.1))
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
  refine cont st2 hpc2 hB2 hsv.1 ⟨hn, fN, fM, fG, fd0, hadd.1⟩ h0 fNone hadd.2 hsv.2.1
    (hfr.mono fun q hq => ?_) (hfr.mono fun q hq => ?_)
  · rcases hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rw [inRange_iff (by omega), hwin] at h
      exact .inr (.inr ⟨h.1, by omega⟩)
  rcases hq with h | h | h
  · have := hnf q (hblk q h)
    omega
  · rw [inRange_iff hbn] at h
    omega
  · rw [inRange_iff (by omega), hwin] at h
    omega


/-- **A `__rust_alloc(n, a)` call** from a walk's leaf, `a` 1 or 8. -/
theorem ra_call {k ret : Nat} {env : Env} {l : Label}
    (hra : Spec (Labels.label l) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hpre : Pre m) {st st1 : MachineState} (hB : XB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {n : Nat} (hn : 0 < n) (hn' : n < 2 ^ 64)
    (hrdi : reg st1.data .rdi = BitVec.ofNat 64 n) {a : Nat} (ha : a = 1 ∨ a = 8)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 a)
    (hpc : Stop.Ok env k st1 (.call l ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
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
    ⟨by rw [RustAlloc.alignOf, hrsi]; rcases ha with rfl | rfl <;> rfl,
      by rw [hsp1, hR8]; omega, hW.1, hW.2, by unfold Apart; omega,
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
    have := frame_d0x hpre hB (q := q) (by omega) (by omega)
    rw [hq] at this
    exact absurd this (by decide)
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB hf2 (fun q hq => ?_) (fun q hq o ho => ?_) (hB.kp.trans (hk1.trans hsv.2.1))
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
  refine ⟨fbKeep hFB hk (hlv p hne), fun q hq => hf q fun hw => ?_, by unfold Apart; omega⟩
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


/-- **A `free(p)` call** of a block fresh since the head, from a walk's leaf. -/
theorem fc_call {k ret : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {st st1 : MachineState} (hB : XB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true)
    {p : BitVec 64} {n : Nat} (hFB : FB d0 st.data.dmem p n)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      (∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) ∨ InRange p n q)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    (hrdi : reg st1.data .rdi = p)
    (hpc : Stop.Ok env k st1 (.call "free" ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => InRange p n q ∨ InRange base size q ∨
        (R m).toNat + 8 - stack ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      (∀ q, ¬InRange p n q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome) →
      (∀ q, q ≠ p → live st2.data.dmem q = live st1.data.dmem q) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hnw := hFB.nw
  unfold NoWrap at hnw
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hwalk : ∀ q : BitVec 64, (∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
      (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat := fun q ⟨p, hp, h1, h2⟩ => by
    obtain ⟨-, a2, a3⟩ := hl' p hp
    exact ⟨by omega, by omega, fun o ho => by have := a3 o ho; omega⟩
  have hrg := hFB.rg
  unfold Apart at hrg
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
    rcases hw with hw | hw
    · have := hwalk _ hw
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hw
      omega
  have hst : stack < 2 ^ 64 := by omega
  have hwin : (win st1.data).toNat = (R m).toNat + 8 - stack := by
    unfold win
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
    omega
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans (hB.kp.trans hk1)
  have hW := part_ok hpre.kMap hpre.kNw hkm1 (b := win st1.data) (n := stack + 8) (by omega) (by omega)
  have hW0 := part_ok (hpre.kMap.of_kept hB.k0) hpre.kNw (Kept.refl _) (b := win st1.data) (n := stack + 8)
    (by omega) (by omega)
  have hpw : Apart p n (win st1.data) (stack + 8) := apart_fresh hFB.pos (by omega) hFB.nw hFB.fresh hW0.1
  have hnf : ∀ q : BitVec 64, d0.get? q = none → q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat :=
    fun q hq => by
      refine Classical.byContradiction fun hc => ?_
      have := frame_d0x hpre hB (q := q) (by omega) (by omega)
      rw [hq] at this
      exact absurd this (by decide)
  have hpre1 : FreePre st1.data := by
    refine ⟨⟨by rw [hsp1, hR8]; omega, hW.1, hW.2, ?_, hdf1.trans (hB.cf.df.trans hpre.df)⟩, .inr ⟨n, ?_⟩⟩
    · unfold Apart
      omega
    · rw [Owned, hrdi, hlv1]
      exact ⟨hFB.lv, hFB.map.of_kept hk1, hFB.nw, hFB.rg, hpw⟩
  refine call_leaf hpc hfree hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hfr, hcs, hk2, hdf2, hlv2⟩ := free_post' (n := n) (by rw [hrdi, hlv1]; exact hFB.lv) hQ
  rw [hrdi] at hfr hk2 hlv2
  have hpd0 : d0.get? p = none := by
    have := hFB.fresh 0 hFB.pos
    rwa [BitVec.add_zero] at this
  have hw2 := hpw
  unfold Apart at hw2
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB (hf1.trans hfr) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
      (hdf2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q hq => ?_)
    · rcases hq with (hq | hq) | hq | hq | hq
      · exact .inl (r_in_Z hpre (hwalk q hq).1 (hwalk q hq).2.1)
      · exact .inr (.inr (fresh_at hFB.fresh hq))
      · exact .inr (.inr (fresh_at hFB.fresh hq))
      · exact .inr (.inl hq)
      · rw [inRange_iff (by omega), hwin] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, g4, hK])
    · intro o ho
      have : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rcases hq with (hq | hq) | hq | hq | hq
      · exact (hwalk q hq).2.2 o ho
      · have := hnf q (fresh_at hFB.fresh hq)
        omega
      · have := hnf q (fresh_at hFB.fresh hq)
        omega
      · rw [inRange_iff hbn] at hq
        omega
      · rw [inRange_iff (by omega), hwin] at hq
        omega
    · have h1 := hk1 q (hB.kp q hq)
      refine hk2 q (fun hin => ?_) h1
      rw [fresh_at hFB.fresh hin] at hq
      exact absurd hq (by decide)
    · have hne : q ≠ p := fun e => by
        rw [e, hpd0] at hq
        exact absurd hq (by decide)
      rw [hlv2 q hne, hlv1]
  refine cont st2 hpc2 hB2 hcs (hfr.mono fun q hq => ?_) hk2 hlv2
  rcases hq with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rw [inRange_iff (by omega), hwin] at h
    exact .inr (.inr ⟨h.1, by omega⟩)

omit [XHostV] in
/-- A byte of a block fresh since the head: outside the frame. -/
theorem fresh_out (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {p q : BitVec 64} {n : Nat}
    (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) (hq : InRange p n q) :
    q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat := by
  refine Classical.byContradiction fun hc => ?_
  have := frame_d0x hpre hB (q := q) (by omega) (by omega)
  rw [fresh_at hf hq] at this
  exact absurd this (by decide)

omit [XHostV] in
/-- **A change inside a block fresh since the head** keeps `XB` and the block. -/
theorem xb_fresh (hpre : Pre m) {st st' : MachineState} (h : XB m i d0 st) {p : BitVec 64} {n : Nat}
    (hFB : FB d0 st.data.dmem p n) (hf : SameOutside st.data.dmem st'.data.dmem (InRange p n))
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) :
    XB m i d0 st' ∧ FB d0 st'.data.dmem p n := by
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hnw := hFB.nw
  unfold NoWrap at hnw
  have hrg := hFB.rg
  unfold Apart at hrg
  have hlv : live st'.data.dmem = live st.data.dmem := live_congr fun j hj => hf _ fun hw => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hw
    omega
  refine ⟨xb_move hpre h hf (fun q hq => .inr (.inr (fresh_at hFB.fresh hq))) (fun q hq o ho => ?_)
    (h.kp.trans hk) hdf hrsp fun q _ => congrFun hlv q, fbKeep hFB hk (congrFun hlv p)⟩
  have : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  have := fresh_out hpre h hFB.fresh hq
  omega

end

end X86.Pilot.NewCall0XChAl
