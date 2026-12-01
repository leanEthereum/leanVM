module

public import X86.Pilot.LeavesInv
public import X86.Spec.EnvKit

/-!
# `leaf::Formula::leaves`: geometry and what a step keeps

The frame's place below the pushes (`geo`), the precondition's separation by name (`Sep`), `Base` through a walk
(`base_walk`) and a callee (`base_call`), the spill through either (`spill_keep`), an input word kept (`keepIn`,
`loadIn`).
-/

namespace X86.Pilot.LeavesGeo

open X86.Sym X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv

@[expose] public section

variable [XHostV]

/-- The precondition's fixed regions, apart, by name. -/
structure Sep (m : MachineData) : Prop where
  tS : Apart (T m) 1112 (selfP m) 64
  tO : Apart (T m) 1112 (outP m) 128
  tOn : Apart (T m) 1112 onesT 128
  tG : Apart (T m) 1112 gT 16
  tP3 : Apart (T m) 1112 p3T 4
  tP4 : Apart (T m) 1112 p4T 4
  tR : Apart (T m) 1112 AccReduce.T 16
  tL : Apart (T m) 1112 GPow.loT 524288
  tH : Apart (T m) 1112 GPow.hiT 524288
  tM : Apart (T m) 1112 GPow.mT 8
  sO : Apart (selfP m) 64 (outP m) 128
  sOn : Apart (selfP m) 64 onesT 128
  oOn : Apart (outP m) 128 onesT 128
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  p34 : Apart p3T 4 p4T 4

theorem sep {m : MachineData} (hpre : Pre m) : Sep m := by
  have h := hpre.sep
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, false_implies, implies_true] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ⟨b2, b3, -, -, -, -, -, -, -⟩, ⟨c3, -, -, -, -, -, -, -⟩,
    -, -, ⟨f6, -, -, -, -⟩, -, -, ⟨i9, -⟩, -⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b2, b3, c3, i9, f6⟩

theorem geo {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (T m).toNat = (rspOf m).toNat - 1104 ∧ (FB m).toNat % 32 = 0 ∧
      (T m).toNat + 8 ≤ (FB m).toNat ∧ (FB m).toNat + 1024 ≤ (SA m).toNat ∧ (T m).toNat + 1112 ≤ 2 ^ 64 := by
  have hl := hpre.kLo
  have hal := hpre.al
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ht : (T m).toNat = (rspOf m).toNat - 1104 := by
    unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  have hfb : (FB m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 1024 := by
    unfold FB; rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; omega
  rw [ht] at k0
  refine ⟨hsa, ht, ?_, ?_, ?_, by omega⟩ <;> omega

theorem fb_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 1024) :
    (FB m + BitVec.ofNat 64 o).toNat = (FB m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem fbNw {m : MachineData} (hpre : Pre m) : NoWrap (FB m) 1024 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold NoWrap; omega

theorem mapFB {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (FB m) 1024 ∧ NoWrap (FB m) 1024 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- A range apart from the stack is apart from the frame. -/
theorem fbApart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : Apart a n (T m) 1112) :
    Apart (FB m) 1024 a n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold Apart at h ⊢
  omega

/-- A byte of the frame lies in the stack below the pushes. -/
theorem fb_in {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : InRange (FB m) 1024 p) :
    (FB m).toNat ≤ p.toNat ∧ p.toNat < (FB m).toNat + 1024 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rwa [inRange_iff (by omega)] at h

/-- A byte of the frame is a byte of the stack. -/
theorem fb_T {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : InRange (FB m) 1024 p) : InRange (T m) 1104 p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have := fb_in hpre h
  rw [inRange_iff (by omega)]
  omega

/-- The caller's words miss the frame. -/
theorem ws_out {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop} (hX : ∀ p, X p → InRange (FB m) 1024 p) :
    ∀ p ∈ ws m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi hx
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hp1 : p.1 ≤ 48 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have := fb_in hpre (hX _ hx)
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- **`Base` through a walk** whose writes lie in the frame (region 0) and miss the constants. -/
theorem base_walk {m : MachineData} (hpre : Pre m) {L : List (Nat × BitVec 64)} {st : MachineState}
    (hB : BaseL m L st) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine st.data R vars ret) S st'.data) (hwf : (Env.ofMachine st.data R vars ret).WF)
    (hr : R[0]? = some (FB m, 1024)) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 1024)) = true) (hav : wordsAvoid L 0 1024 lim = true)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : BaseL m L st' := by
  have hnw := fbNw hpre
  have hf := X86.Match.sameOutside_lim hm hwf hw (b := FB m) (sz := 1024) hr hnw hl
  have hX : ∀ a, (∃ p ∈ lim, InRange (FB m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) a) → InRange (FB m) 1024 a :=
    fun a ⟨p, hp, h⟩ => by
      have hq := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      by_cases hle : p.2.1 ≤ p.2.2
      · exact h.widen0 (by omega) hnw
      · rw [show p.2.2 - p.2.1 = 0 by omega] at h; exact absurd h (Nat.not_lt_zero _)
  refine ⟨hrbp.trans hB.rbp, hB.cf.keep hf (ws_out hpre hX) hm.df (hm.kept hwf),
    hB.cc.walk hm hwf hw hr hav fun q hq hq0 => ?_, (hB.fr.trans hf).mono fun p hp => hp.elim id fun h => fb_T hpre
        (hX p h)⟩
  have h := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact absurd h.1 hq0

/-- **`Base` through a callee** whose frame lies in the frame and misses the constants. -/
theorem base_call {m : MachineData} (hpre : Pre m) {L : List (Nat × BitVec 64)} {st st' : MachineState}
    (hB : BaseL m L st)
    (hsv : Saved st.data st'.data) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → InRange (FB m) 1024 p) (hav : ∀ p ∈ L, ∀ j < 8, ¬X
        (FB m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) :
    BaseL m L st' :=
  ⟨(hsv.1 .rbp rfl).trans hB.rbp, hB.cf.call hsv hf (ws_out hpre hX), hB.cc.call hsv hf hav,
    (hB.fr.trans hf).mono fun p hp => hp.elim id fun h => fb_T hpre (hX p h)⟩

/-- **The spill through a frame below 736.** -/
theorem spill_keep {m : MachineData} (hpre : Pre m) {t : Nat} {d d' : DataMem} (h : Spill m t d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → p.toNat < (FB m).toNat + 736) :
    Spill m t d' := by
  intro w hw
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold fwd
  rw [hf.word fun i hi hx => by
    have := hX _ hx
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
    omega]
  exact h w hw

/-- A walk's writes in region 0 below `hi`. -/
theorem lim_below {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} {hi : Nat}
    (hl : lim.all (fun p => decide (p.2.2 ≤ hi)) = true) (hh : hi ≤ 1024) {a : BitVec 64}
    (h : ∃ p ∈ lim, InRange (FB m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) a) : a.toNat < (FB m).toNat + hi := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  obtain ⟨p, hp, hin⟩ := h
  have hq := List.all_eq_true.mp hl p hp
  simp only [decide_eq_true_eq] at hq
  by_cases hlo : p.2.1 ≤ p.2.2
  · by_cases hz : p.2.2 - p.2.1 = 0
    · rw [hz] at hin; exact absurd hin (Nat.not_lt_zero _)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega
  · rw [show p.2.2 - p.2.1 = 0 by omega] at hin; exact absurd hin (Nat.not_lt_zero _)

/-- An input word: apart from the stack, it keeps the entry's value. -/
theorem keepIn {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (InRange (T m) 1104))
    {a : BitVec 64} {n o : Nat} (hn : NoWrap a n) (hT : Apart a n (T m) 1112) (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold NoWrap at hn
  unfold Apart at hT
  refine hf.word fun i hi hx => ?_
  have := (inRange_iff (by omega)).mp hx
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- An environment's load of an input word, as the entry's. -/
theorem loadIn [Labels] {m : MachineData} (hpre : Pre m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (InRange (T m) 1104)) (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {a : BitVec 64} {n o : Nat} (hr : R[r]? = some (a, n))
    (hmap : Mapped m.dmem a n) (hn : NoWrap a n) (hT : Apart a n (T m) 1112) (ho : o + 8 ≤ n) :
    (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = word m.dmem (a + BitVec.ofNat 64 o) :=
  (load_eq hr (hmap.of_kept hk) ho).trans (keepIn hpre hf hn hT ho)

omit [XHostV] in
/-- A frame word as an environment's load. -/
theorem loadF [Labels] {m : MachineData} {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hr : R[0]? = some (FB m, 1024)) (hmap : Mapped d.dmem (FB m) 1024) {o : Nat}
    (ho : o + 8 ≤ 1024) : (Sym.load 0 o 8).eval (Env.ofMachine d R vars ret) = fwd m d.dmem o :=
  load_eq hr hmap ho

omit [XHostV] in
/-- A constant of the frame. -/
theorem cst_at {m : MachineData} {L : List (Nat × BitVec 64)} {st : MachineState} (hB : BaseL m L st) {o : Nat}
    {v : BitVec 64} (h : (o, v) ∈ L) : fwd m st.data.dmem o = v :=
  hB.cc.word_at h

end

end X86.Pilot.LeavesGeo
