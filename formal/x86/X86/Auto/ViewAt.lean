module

public import X86.Auto.View
public import X86.Auto.Outer

/-!
# Views at a cut

Cells cut and joined (`Sep.cut`, `Sep.join`: a stack range split into the callees' window and the frame's pieces, the
window joined with the return slot at a call), a leaf's writes as an `Eff` over frame pieces (`At2H.leafEff0`, its
`limOf S` decided), a callee's `Eff` as `At2H.callOAt`'s frame (`Eff.callO`, `At2H.inLim0`), and a cell unchanged
since the entry (`SameOn.ofOut`).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [AllocModel] {d d' : DataMem} {own ro : List Rng}

/-- **A cell cut in two** at offset `o < n`. -/
theorem Sep.cut {pre post : List Rng} {x : BitVec 64} {n o : Nat} (h : Sep d (pre ++ (x, n) :: post) ro)
    (ho : o < n) : Sep d (pre ++ (x, o) :: (x + BitVec.ofNat 64 o, n - o) :: post) ro := by
  have hc : (x, n) ∈ pre ++ (x, n) :: post ++ ro := by simp
  have hnw := h.nw _ hc
  unfold NoWrap at hnw
  dsimp only at hnw
  have e : (x + BitVec.ofNat 64 o).toNat = x.toNat + o := toNat_add_ofNat _ _ (by omega)
  have wa : Wi (x, o) (x, n) := ⟨Nat.le_refl _, by dsimp only; omega⟩
  have wb : Wi (x + BitVec.ofNat 64 o, n - o) (x, n) := ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hab : Ap (x, o) (x + BitVec.ofNat 64 o, n - o) := .inr (.inr (.inl (by dsimp only; omega)))
  have hcont : ∀ c ∈ pre ++ (x, o) :: (x + BitVec.ofNat 64 o, n - o) :: post ++ ro,
      ∃ C ∈ pre ++ (x, n) :: post ++ ro, Wi c C := fun c hc' => by
    simp only [List.mem_append, List.mem_cons] at hc'
    rcases hc' with (h1 | rfl | rfl | h1) | h1
    · exact ⟨c, by simp [h1], wi_refl c⟩
    · exact ⟨_, hc, wa⟩
    · exact ⟨_, hc, wb⟩
    · exact ⟨c, by simp [h1], wi_refl c⟩
    · exact ⟨c, by simp [h1], wi_refl c⟩
  have hpw := h.pw
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨p1, ⟨p2, p3⟩, p4⟩ := hpw
  refine ⟨fun c hc' => ?_, fun c hc' => ?_, fun c hc' => ?_, ?_, fun u hu y hy => ?_⟩
  · obtain ⟨C, hC, hw⟩ := hcont c hc'
    exact mapped_sub (h.map C hC) (h.nw C hC) hw.1 hw.2
  · obtain ⟨C, hC, hw⟩ := hcont c hc'
    exact nowrap_within hw (h.nw C hC)
  · obtain ⟨C, hC, hw⟩ := hcont c hc'
    exact apart_wi hw (h.reg C hC)
  · rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons]
    refine ⟨p1, ⟨fun v hv => ?_, fun v hv => ap_wi wb (wi_refl v) (p2 v hv), p3⟩, fun u hu v hv => ?_⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact hab
      · exact ap_wi wa (wi_refl v) (p2 v hv)
    · have hcu := p4 u hu (x, n) (List.mem_cons_self ..)
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ap_wi (wi_refl u) wa hcu
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ap_wi (wi_refl u) wb hcu
      · exact p4 u hu v (List.mem_cons_of_mem _ hv)
  · have hown : ∀ c ∈ pre ++ (x, n) :: post, ∀ y ∈ ro, Ap c y := h.ro
    simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with h1 | rfl | rfl | h1
    · exact hown u (by simp [h1]) y hy
    · exact ap_wi wa (wi_refl y) (hown _ (by simp) y hy)
    · exact ap_wi wb (wi_refl y) (hown _ (by simp) y hy)
    · exact hown u (by simp [h1]) y hy

/-- **Two adjacent owned cells joined** (the first, then the one at its end). -/
theorem Sep.join {post : List Rng} {x y : BitVec 64} {n l : Nat}
    (h : Sep d ((x, n) :: (y, l) :: post) ro) (hy : y.toNat = x.toNat + n) (hg : Apart x (n + l) base size) :
    Sep d ((x, n + l) :: post) ro := by
  have h1 : (x, n) ∈ (x, n) :: (y, l) :: post ++ ro := by simp
  have h2 : (y, l) ∈ (x, n) :: (y, l) :: post ++ ro := by simp
  have n1 := h.nw _ h1
  have n2 := h.nw _ h2
  unfold NoWrap at n1 n2
  dsimp only at n1 n2
  have hm1 := h.map _ h1
  have hm2 := h.map _ h2
  have hpw := h.pw
  rw [List.pairwise_cons, List.pairwise_cons] at hpw
  obtain ⟨q1, q2, q3⟩ := hpw
  have hro : ∀ c ∈ (x, n) :: (y, l) :: post, ∀ z ∈ ro, Ap c z := h.ro
  have ap2 : ∀ z : Rng, Ap (x, n) z → Ap (y, l) z → Ap (x, n + l) z := fun z a1 a2 => by
    rcases a1 with a1 | a1 | a1
    · rcases a2 with a2 | a2 | a2
      · exact .inl (by dsimp only at *; omega)
      · exact .inr (.inl a2)
      · exact .inr (.inr (by unfold Apart at *; dsimp only at *; omega))
    · exact .inr (.inl a1)
    · by_cases hz : z.2 = 0
      · exact .inr (.inl hz)
      rcases a2 with a2 | a2 | a2
      · exact .inr (.inr (by unfold Apart at *; dsimp only at *; omega))
      · exact .inr (.inl a2)
      · exact .inr (.inr (by unfold Apart at *; dsimp only at *; omega))
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, ?_, fun u hu z hz => ?_⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · intro i hi
      by_cases hin : i < n
      · exact hm1 i hin
      · have := hm2 (i - n) (by dsimp only at hi; omega)
        rwa [show y + BitVec.ofNat 64 (i - n) = x + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by dsimp only at hi; omega)]
          omega] at this
    · exact h.map c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  · rcases List.mem_cons.mp hc with rfl | hc
    · unfold NoWrap; dsimp only; omega
    · exact h.nw c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hg
    · exact h.reg c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  · exact List.Pairwise.cons (fun z hz => ap2 z (q1 z (List.mem_cons_of_mem _ hz)) (q2 z hz)) q3
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact ap2 z (hro _ (List.mem_cons_self ..) z hz) (hro _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) z hz)
    · exact hro u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)) z hz

omit [AllocModel] in
/-- A cell whose bytes miss `X`, which a change keeps outside of. -/
theorem SameOn.ofOut {c : Rng} {X : BitVec 64 → Prop} (hs : SameOutside d d' X) (hX : ∀ a, In c a → ¬ X a) :
    SameOn d d' c := fun a ha => hs a (hX a ha)

/-- **A callee's effect as `At2H.callOAt`'s frame**: each of its cells in the call's dirty ranges or window. -/
theorem Eff.callO {d1 d2 : DataMem} {F : List Rng} (he : Eff d1 d2 F) {L W : BitVec 64 → Prop}
    {J : List (BitVec 64 × Nat)} (hF : ∀ c ∈ F, ∀ a, In c a → L a ∨ W a) :
    SameOutside d1 d2 fun a => L a ∨ W a ∨ InRange base size a ∨ d1.get? a = none ∨ InOuter J a :=
  he.same.mono fun a h => by
    rcases h with ⟨c, hc, ha⟩ | h | h
    · rcases hF c hc a ha with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))

end

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- The frame's base. -/
abbrev fb (m0 : MachineData) (fsz : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz

/-- A frame piece's byte is in a call's dirty ranges that list it. -/
theorem At2H.inLim0 (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8))
    {clim : List (Nat × Nat × Nat)} {lo hi : Nat} (hq : (0, lo, hi) ∈ clim) (hhi : hi ≤ fsz + 8) {a : BitVec 64}
    (ha : In (fb m0 fsz + BitVec.ofNat 64 lo, hi - lo) a) : InLim (A.envAt k g st.data) clim a := by
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr]
    rfl
  have hn := hA.wf.noWrap 0 (g 17) (fsz + 8) hb
  rw [Fixed.frame hA.fixed] at hn hb
  simp only [fb] at ha
  have hlo : lo < hi := by
    rcases Nat.lt_or_ge lo hi with h | h
    · exact h
    · unfold In InRange at ha; dsimp only at ha; omega
  rw [In, inRange_iff (by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega)] at ha
  dsimp only at ha
  rw [toNat_add_ofNat _ _ (by omega)] at ha
  exact ⟨(0, lo, hi), hq, _, _, hb, by dsimp only; omega, by dsimp only; omega⟩

variable [AllocModel] in
/-- **A leaf's writes**, all in the frame (`limOf S = L`, decided), as an `Eff` over frame pieces; nothing else
written. -/
theorem At2H.leafEff0 (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8)) {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {L : List (Nat × Nat × Nat)} (h0 : limOf S = L)
    (hl : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ fsz + 8)) = true) :
    Eff st.data.dmem d.dmem (L.map fun q => (fb m0 fsz + BitVec.ofNat 64 q.2.1, q.2.2 - q.2.1)) ∧
      SameOutside st.data.dmem d.dmem fun a => ∃ c ∈ L.map fun q => (fb m0 fsz + BitVec.ofNat 64 q.2.1,
        q.2.2 - q.2.1), In c a := by
  have hs : SameOutside st.data.dmem d.dmem fun a => ∃ c ∈ L.map fun q => (fb m0 fsz + BitVec.ofNat 64 q.2.1,
      q.2.2 - q.2.1), In c a := fun a ha =>
    hm.sameOutside_within hA.wf (writesWithin_limOf S) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha ⟨_,
      List.mem_map_of_mem (h0 ▸ hq), by
    rw [h0] at hq
    have hq' := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    have hb' : (A.regions g)[0]? = some (b, sz) := by rw [← hq'.1]; exact hb
    rw [Cut.regions_get, hr] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hn := hA.wf.noWrap 0 (g 17) (fsz + 8) (by rw [← hq'.1]; exact hb)
    rw [Fixed.frame hA.fixed] at hn h1 h2
    simp only [fb]
    rw [In, inRange_iff (by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega)]
    dsimp only
    rw [toNat_add_ofNat _ _ (by omega)]
    omega⟩
  exact ⟨⟨hs.mono fun a h => .inl h, hm.kept hA.wf⟩, hs⟩

/-- A register holding a frame address. -/
theorem At2H.reg0 (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8)) {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) {r : Reg64} (o : Nat) (h : S.reg r = some (.ptr 0 (o : Nat))) :
    d.regs.get64 r = fb m0 fsz + BitVec.ofNat 64 o := by
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr]
    rfl
  rw [hm.regs r _ h, eval_ptr hb o, Fixed.frame hA.fixed]

end

section
variable [AllocModel] {d d' : DataMem} {own ro : List Rng} {R : BitVec 64 → Option Nat} {B : List Rng}

theorem Sep.cell (h : Sep d own ro) {c : Rng} (hc : c ∈ own ++ ro) :
    Mapped d c.1 c.2 ∧ NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size := ⟨h.map c hc, h.nw c hc, h.reg c hc⟩

/-- A read-only and an owned cell, both nonempty: apart. -/
theorem Sep.apart_ro (h : Sep d own ro) {x y : Rng} (hx : x ∈ own) (hy : y ∈ ro) (h1 : 0 < x.2) (h2 : 0 < y.2) :
    Apart y.1 y.2 x.1 x.2 := ((h.ro x hx y hy).apart h1 h2).symm

/-- A footprint matched into owned cells: no wrap, apart from the registry. -/
theorem Sep.foot (h : Sep d own ro) {F : List Rng} {I : List Nat} (hF : All2 (WIn own) I F) :
    ∀ c ∈ F, NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size := fun c hc => by
  obtain ⟨i, _, hw⟩ := forall₂_mem hF hc
  have := h.wIn (wIn_append hw)
  exact ⟨this.2.1, this.2.2⟩

omit [AllocModel] in
/-- A fresh block's bytes were not data memory. -/
theorem fresh_none {p : BitVec 64} {n : Nat} (hnw : NoWrap p n) (h : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    {a : BitVec 64} (ha : In (p, n) a) : d.get? a = none := by
  unfold NoWrap at hnw
  have h' := (inRange_iff hnw).mp ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
  exact h i hi

/-- The registry through a change of cells apart from it. -/
theorem Live.leaf (h : Live R d B) {F : List Rng} (hs : SameOutside d d' fun a => ∃ c ∈ F, In c a)
    (hF : ∀ c ∈ F, NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size) : Live R d' B :=
  h.same fun a ha => hs a fun ⟨c, hc, h'⟩ => not_in_apart (hF c hc).1 base_nw (hF c hc).2 h' ha

/-- A block live now: live as `R` says, or one of `B`'s, whose bytes were not data memory at `d0`. -/
theorem Live.amb (h : Live R d B) {d0 : DataMem} (hB : ∀ b ∈ B, ∀ p, In b p → d0.get? p = none) {x : BitVec 64}
    {n : Nat} (hx : live d x = some n) : R x = some n ∨ ∀ p, InRange x n p → d0.get? p = none := by
  by_cases hm : x ∈ B.map Prod.fst
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    rw [h.blk b hb] at hx
    obtain rfl := Option.some.inj hx
    exact .inr (hB b hb)
  · exact .inl (by rw [← h.rest x hm]; exact hx)

end

end

end X86.Auto.V
