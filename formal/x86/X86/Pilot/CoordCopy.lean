module

public import X86.Pilot.CoordLoop

/-!
# `tables::C::coord`, `S`'s loop: the copy

Back from turn `j`'s call (`AtC`), `wC` copies the `Coord` from this frame at 32 into the buffer's element `j` (region
1 of `EC`), then the head of turn `j + 1`, or, after the last, writes the `Vec` to the output (region 2) and returns.
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

theorem addK (a : BitVec 64) (c x : Nat) :
    BitVec.ofNat 64 c + (a + BitVec.ofNat 64 (c * x)) = a + BitVec.ofNat 64 (c * (x + 1)) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

variable [XHostV] [AllocModel]

/-- After the call: the frame (region 0), the buffer's element `j` (1), the output (2). -/
noncomputable abbrev EC (m : MachineData) (pb : BitVec 64) (j : Nat) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B m, 120), (pb + BitVec.ofNat 64 (32 * j), 32), (outOf m, 32)] (fun _ => 0) 0

/-- The element apart from the frame and the output. -/
theorem atc_geo {k : Nat} {m : MachineData} {q : BitVec 64} {cs : List C} {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hpre : Pre m) (hA : AtC k m q cs pb j st) :
    Apart (pb + BitVec.ofNat 64 (32 * j)) 32 (B m) 120 ∧ Apart (pb + BitVec.ofNat 64 (32 * j)) 32 (outOf m) 32 ∧
      (pb + BitVec.ofNat 64 (32 * j)).toNat = pb.toNat + 32 * j := by
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hj := hA.lt
  have hfn := hA.fnw
  unfold NoWrap at hfn
  have hpe : (pb + BitVec.ofNat 64 (32 * j)).toNat = pb.toNat + 32 * j := toNat_add_ofNat _ _ (by omega)
  refine ⟨LeafCoord.apart_of_notIn (by decide) (by decide) (hA.fnw.shift (by omega) (by decide)) fun i hi h => ?_,
    LeafCoord.apart_of_notIn (by decide) (by decide) (hA.fnw.shift (by omega) (by decide)) fun i hi h => ?_, hpe⟩
  · have hn := not_in_of_none hpre.kMap hpre.kNw (hA.fy (32 * j + i) (by omega)).1
    rw [← add_ofNat_add] at h
    rw [inRange_iff (by omega)] at h hn
    omega
  · have hn := not_in_of_none hpre.oMap hpre.oNw (hA.fy (32 * j + i) (by omega)).1
    rw [← add_ofNat_add] at h
    exact hn h

theorem ec_wf {k : Nat} {m : MachineData} {q : BitVec 64} {cs : List C} {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hpre : Pre m) (hA : AtC k m q cs pb j st) : (EC m pb j st).WF := by
  obtain ⟨a1, a2, hpe⟩ := atc_geo hpre hA
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  have hk := hA.cf.kept
  have hkm := kmap hpre hk
  have hom := hpre.oMap.of_kept hk
  have hj := hA.lt
  have hfn := hA.fnw
  unfold NoWrap at hfn
  have hem : Mapped st.data.dmem (pb + BitVec.ofNat 64 (32 * j)) 32 := hA.fmap.shift (by omega)
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have g6 := hpre.ok
  unfold Apart at a1 a2 g6
  have hb : (B m).toNat + 120 ≤ 2 ^ 64 := by omega
  have hbo : (outOf m).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 120 ≤ (outOf m).toNat := by omega
  clear g6
  env_auto

theorem ec_match {k : Nat} {m : MachineData} {q : BitVec 64} {cs : List C} {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hA : AtC k m q cs pb j st) : Match (EC m pb j st) SC st.data := by
  have h0 : Match (EC m pb j st) (init [120, 32, 32] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
      trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show st.data.regs.get64 .r12 = (EC m pb j st).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := pb + BitVec.ofNat 64 (32 * j)) (n := 32) rfl, hA.r12,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  · show st.data.regs.get64 .rbx = (EC m pb j st).base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 32) rfl, hA.rbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm

/-- The copy's words. -/
theorem ec_copy {k : Nat} {m : MachineData} {q : BitVec 64} {cs : List C} {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hpre : Pre m) (hA : AtC k m q cs pb j st) {S : SState} {st' : MachineState}
    (hm' : Match (EC m pb j st) S st'.data) (hr : S.regions = [120, 32, 32])
    (hall : ((List.range 4).all fun i => loadSym S.mem 1 (8 * i) 8 == .load 0 (32 + 8 * i) 8) = true) :
    ∀ i < 4, word st'.data.dmem (pb + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * i)) =
      word st.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  rw [hm'.word (ec_wf hpre hA) (r := 1) (sz := 32) (by rw [hr]; rfl) rfl (o := 8 * i) (by omega),
    beq_iff_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi)), ← add_ofNat_add]
  exact load_eq (r := 0) rfl (kmap hpre hA.cf.kept) (by omega)

/-- The bytes `wC` may write: the frame's 8 at 24, the element, the output. -/
def X1 (m : MachineData) (pb : BitVec 64) (j : Nat) (a : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 24) 8 a ∨ InRange (pb + BitVec.ofNat 64 (32 * j)) 32 a ∨ InRange (outOf m) 32 a

/-- The elements' buffers and the first `j` elements miss `wC`'s writes. -/
theorem ec_miss {k : Nat} {m : MachineData} {q : BitVec 64} {cs : List C} {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hpre : Pre m) (hA : AtC k m q cs pb j st) :
    (∀ a, Yp m pb (32 * cs.length) a → ¬X1 m pb j a) ∧
      (∀ i < j, ∀ i' < 32, ¬X1 m pb j (pb + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 i')) := by
  obtain ⟨-, -, hpe⟩ := atc_geo hpre hA
  have hj := hA.lt
  have hfn := hA.fnw
  unfold NoWrap at hfn
  refine ⟨fun a ha h => ?_, fun i hi i' hi' h => ?_⟩
  · rcases h with h | h | h
    · exact not_in_of_none hpre.kMap hpre.kNw ha.1.1 ((inF hpre h (by decide) (by decide)).mono (by omega))
    · exact ha.2 (by rw [inRange_iff (by omega)] at h ⊢; omega)
    · exact not_in_of_none hpre.oMap hpre.oNw ha.1.1 h
  · rw [← add_ofNat_add] at h
    have hy := hA.fy (32 * i + i') (by omega)
    have hx : (pb + BitVec.ofNat 64 (32 * i + i')).toNat = pb.toNat + (32 * i + i') :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h | h
    · exact not_in_of_none hpre.kMap hpre.kNw hy.1 ((inF hpre h (by decide) (by decide)).mono (by omega))
    · rw [inRange_iff (by omega)] at h; omega
    · exact not_in_of_none hpre.oMap hpre.oNw hy.1 h

/-- A byte of the buffer was not data memory. -/
theorem ec_fresh {k : Nat} {m : MachineData} {q : BitVec 64} {cs : List C} {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hpre : Pre m) (hA : AtC k m q cs pb j st) {a : BitVec 64}
    (h : InRange (pb + BitVec.ofNat 64 (32 * j)) 32 a) : m.dmem.get? a = none := by
  obtain ⟨-, -, hpe⟩ := atc_geo hpre hA
  have hj := hA.lt
  have hfn := hA.fnw
  unfold NoWrap at hfn
  rw [inRange_iff (by omega)] at h
  have := (hA.fy (a.toNat - pb.toNat) (by omega)).1
  rwa [show pb + BitVec.ofNat 64 (a.toNat - pb.toNat) = a by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- **The copy**: the head of turn `j + 1`, or the output and the return. -/
theorem copyStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {cs : List C}
    (hs : SOk m q cs) {pb : BitVec 64} {j : Nat} {st : MachineState} (hA : AtC k m q cs pb j st) :
    Eventually (stepX)
      (fun st' => Head k m q cs pb (j + 1) st' ∨ RetC m (.sum (C.coordL (baseOf m) cs)) st') st := by
  have hwf2 := ec_wf hpre hA
  have hm2 := ec_match hA
  obtain ⟨a1, a2, hpe⟩ := atc_geo hpre hA
  obtain ⟨hYX, hTop⟩ := ec_miss hpre hA
  have hj := hA.lt
  have hlt := hs.lt
  have hk := hA.cf.kept
  have hkm := kmap hpre hk
  have hom := hpre.oMap.of_kept hk
  have hfn := hA.fnw
  unfold NoWrap at hfn
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hr13 : (BitVec.ofNat 64 j + BitVec.ofNat 64 1).toNat = j + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  ok_split wC_ok with c12 c13 c15 csp ckp ccp cww cr rsp1 rpo rcp rtag rw8 rw16 rw24 rww rr
  walk_leaves hp wC hwf2 hA.pc hm2 [hA.rbp, hA.r13, BitVec.toNat_add] as st3 hm3 hc3 hpc3
  · have hj1 : j + 1 < cs.length := by leaf_nat hc3 [hA.rbp, hA.r13, BitVec.toNat_add]
    have hk3 := hm3.kept hwf2
    have hf0 : SameOutside st.data.dmem st3.data.dmem (InRange (pb + BitVec.ofNat 64 (32 * j)) 32) := by
      have h := hm3.sameOutside_range hwf2 cww (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl
        (by unfold NoWrap; omega) (by decide)
      simp only [add_ofNat_zero, Nat.sub_zero] at h
      exact h
    have hf0' : SameOutside st.data.dmem st3.data.dmem (X1 m pb j) := hf0.mono fun a h => .inr (.inl h)
    have helem3 := hA.elem.move (bytes_of_words hA.elem.mapped ((hA.fmap.shift (by omega)).of_kept hk3)
      (ec_copy hpre hA hm3 cr ccp)) hf0' fun a ha _ => hYX a ha
    have hwk : ∀ o, o + 8 ≤ 120 → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
        word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => hf0.word fun i hi h => by
      unfold Apart at a1
      have hbi : (B m + BitVec.ofNat 64 (o + i)).toNat = (B m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
      rw [← add_ofNat_add, inRange_iff (by omega)] at h
      omega
    refine .done _ (.inl ⟨hpc3, hj1, (hm3.regs .r12 _ c12).trans ?_, (hm3.regs .r13 _ c13).trans ?_,
      (hm3.regs .r15 _ c15).trans ?_, (reg_all hm3 ckp (q := .rbp) (by simp)).trans hA.rbp,
      (reg_all hm3 ckp (q := .r14) (by simp)).trans hA.r14, (reg_all hm3 ckp (q := .rbx) (by simp)).trans hA.rbx,
      (hm3.regs .rsp _ csp).trans (eval_ptr rfl 8),
      hA.cf.walk hm3 hwf2 cww (r := 0) (sz := 120) rfl rfl fun q hq hne b sz' hb => ?_,
      (hwk 8 (by decide)).trans hA.w8, (hwk 16 (by decide)).trans hA.w16, hA.fnw, hA.fy, hA.fmap.of_kept hk3,
      fun i h hi => ?_, (hA.frame.trans hf0).mono fun a h => h.elim id fun h => .inr (.inr (ec_fresh hpre hA h))⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .r12) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r12, addK]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r13, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r15) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r15, addK]
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact a1
    · rcases Nat.lt_or_ge i j with hij | hij
      · exact (hA.done i h hij).congr hf0' (fun a ha _ => hYX a ha) (hTop i hij)
      · obtain rfl : i = j := by omega
        exact helem3
  · have hj1 : j + 1 = cs.length := by leaf_nat hc3 [hA.rbp, hA.r13, BitVec.toNat_add]
    have hk3 := hm3.kept hwf2
    have hb24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    have hf3 : SameOutside st.data.dmem st3.data.dmem (X1 m pb j) := by
      unfold Apart at a1 a2
      refine (hm3.sameOutside_within hwf2 rww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        exact .inl (by rw [inRange_iff (by omega), hb24]; omega)
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        exact .inr (.inr (by rw [inRange_iff hpre.oNw]; omega))
    have helem3 := hA.elem.move (bytes_of_words hA.elem.mapped ((hA.fmap.shift (by omega)).of_kept hk3)
      (ec_copy hpre hA hm3 rr rcp)) hf3 fun a ha _ => hYX a ha
    have hom3 := hom.of_kept hk3
    have htag : TagAt st3.data.dmem (outOf m) 6 := tagAt_of (hom3.mono (by decide)) (by
      have h := wordN_walk hm3 hwf2 (r := 2) (o := 0) (w := 4) (sz := 32) (by rw [rr]; rfl) rfl (by decide)
        (by decide)
      rw [add_ofNat_zero, rtag] at h
      exact h)
    have hw16 : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = pb := by
      rw [hm3.word hwf2 (r := 2) (sz := 32) (by rw [rr]; rfl) rfl (o := 16) (by decide), rw16]
      show (EC m pb j st).load 0 16 8 = pb
      rw [load_eq (r := 0) rfl hkm (by decide)]
      exact hA.w16
    have hw24 : word st3.data.dmem (outOf m + BitVec.ofNat 64 24) =
        BitVec.ofNat 64 (C.coordL (baseOf m) cs).length := by
      rw [hm3.word hwf2 (r := 2) (sz := 32) (by rw [rr]; rfl) rfl (o := 24) (by decide), rw24, C.coordL_length]
      exact hA.rbp
    have hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = m.regs.get64 r :=
      exit_saved hm3 rfl hkm rpo (fun p hp => ?_) (fun q hq hn => absurd ?_ hn)
    · refine .done _ (.inr ⟨exit_ret (r := 0) rfl hkm (o := 112) (by decide) (hA.cf.word_at (by simp [ws])) hpc3,
        exit_rsp hm3 rfl rsp1 (k := 120) (by rw [← bk m, BitVec.add_assoc]; congr 1),
        .sum (q := pb) htag hom3 hw16 hw24 (by rw [C.coordL_length]; omega) (by rw [C.coordL_length]; exact hA.fnw)
          (fun i hi => hA.fy i (by rw [C.coordL_length] at hi; exact hi)) (fun i hi => ?_),
        (hA.frame.trans hf3).mono fun a h => ?_, hsv, hk.trans hk3, hm3.df.trans hA.cf.df⟩)
      · have hi' : i < cs.length := by rw [C.coordL_length] at hi; exact hi
        rw [C.coordL_get (baseOf m) cs i hi']
        rcases Nat.lt_or_ge i j with hij | hij
        · exact ((hA.done i hi' hij).congr hf3 (fun a ha _ => hYX a ha) (hTop i hij)).mono fun a h => h.1
        · obtain rfl : i = j := by omega
          exact helem3.mono fun a h => h.1
      · rcases h with h | h
        · unfold Wl at h
          rcases h with h | h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · unfold X1 at h
          rcases h with h | h | h
          · exact .inr (.inl (inF hpre h (by decide) (by decide)))
          · exact .inr (.inr (.inr (ec_fresh hpre hA h)))
          · exact .inl h
    · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
    · have h := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]

end

end X86.Pilot.Coord
