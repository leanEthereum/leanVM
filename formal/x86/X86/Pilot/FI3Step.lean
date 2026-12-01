module

public import X86.Pilot.FI3Copy

/-!
# `Vec<Coord>::from_iter` over `&[C]` by `coord`, the copy step

From `AtC`: `wC` to the head of turn `j + 1`, or, after the last element, the `Vec` written to `out` and the return
(`copyStep`).
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

theorem addK (a : BitVec 64) (c x : Nat) :
    BitVec.ofNat 64 c + (a + BitVec.ofNat 64 (c * x)) = a + BitVec.ofNat 64 (c * (x + 1)) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

variable [XHostV] [AllocModel]

/-- **The copy**: the head of turn `j + 1`, or `out` and the return. -/
theorem copyStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {pb : BitVec 64} {j : Nat}
    {st : MachineState} (hA : AtC k m pb j st) :
    Eventually (stepX) (fun st' => Head k m pb (j + 1) st' ∨ Ret m st') st := by
  obtain ⟨hpc, hL, hel0⟩ := hA
  have hwf2 := ec_wf hpre hL
  have hm2 := ec_match hpre hL
  obtain ⟨a1, a2, hpe⟩ := atc_geo hpre hL
  obtain ⟨hYX, hTop⟩ := ec_miss hpre hL
  have hj := hL.lt
  have hlen := hpre.len
  have hn32 := hpre.n32
  have hjc : j < (csOf m).length := by omega
  have hel := hel0 hjc
  have hk := hL.cf.kept
  have hkm := kmap hpre hk
  have hom := hpre.oMap.of_kept hk
  have hfn := hL.fnw
  unfold NoWrap at hfn
  obtain ⟨g1, g2, g3⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dM m + stack + 272 := rfl
  have hr1 : (BitVec.ofNat 64 j + BitVec.ofNat 64 1).toNat = j + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  ok_split wC_ok with c12 cbp c14 csp ckp ccp cww cr rsp1 rpo rcp r0 r8 r16 rww rr
  walk_leaves hp wC hwf2 hpc hm2 [hL.rbp, hL.r13, BitVec.toNat_add] as st3 hm3 hc3 hpc3
  · have hj1 : j + 1 < nOf m := by leaf_nat hc3 [hL.rbp, hL.r13, BitVec.toNat_add]
    have hk3 := hm3.kept hwf2
    have hf0 : SameOutside st.data.dmem st3.data.dmem (InRange (pb + BitVec.ofNat 64 (32 * j)) 32) := by
      have h := hm3.sameOutside_range hwf2 cww (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl
        (by unfold NoWrap; omega) (by decide)
      simp only [add_ofNat_zero, Nat.sub_zero] at h
      exact h
    have hf0' : SameOutside st.data.dmem st3.data.dmem (X1 m pb j) := hf0.mono fun a h => .inr (.inl h)
    have helem3 := hel.move (Coord.bytes_of_words hel.mapped ((hL.fmap.shift (by omega)).of_kept hk3)
      (ec_copy hpre hL hm3 cr ccp)) hf0' fun a ha _ => hYX a ha
    have hwk : ∀ o, o + 8 ≤ 136 → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
        word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => hf0.word fun i hi h => by
      unfold Apart at a1
      have hbi : (B m + BitVec.ofNat 64 (o + i)).toNat = (B m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
      rw [← add_ofNat_add, inRange_iff (by omega)] at h
      omega
    refine .done _ (.inl ⟨hpc3, hj1, (hm3.regs .r12 _ c12).trans ?_, (hm3.regs .rbp _ cbp).trans ?_,
      (hm3.regs .r14 _ c14).trans ?_, (reg_all hm3 ckp (q := .r13) (by simp)).trans hL.r13,
      (reg_all hm3 ckp (q := .rbx) (by simp)).trans hL.rbx, (reg_all hm3 ckp (q := .r15) (by simp)).trans hL.r15,
      (hm3.regs .rsp _ csp).trans (eval_ptr rfl 8),
      hL.cf.walk hm3 hwf2 cww (r := 0) (sz := 136) rfl rfl fun q hq hne b sz' hb => ?_,
      (hwk 16 (by decide)).trans hL.w16, (hwk 24 (by decide)).trans hL.w24, (hwk 32 (by decide)).trans hL.w32,
      hL.fnw, hL.fy, hL.fmap.of_kept hk3, fun i h hi => ?_,
      (hL.frame.trans hf0).mono fun a h => h.elim id fun h => .inr (.inr (ec_fresh hpre hL h))⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .r12) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL.r12, addK]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL.rbp, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL.r14, addK]
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact a1
    · rcases Nat.lt_or_ge i (j + 1) with hij | hij
      · rcases Nat.lt_or_ge i j with hij' | hij'
        · exact (hL.done i h hij').congr hf0' (fun a ha _ => hYX a ha) (hTop i hij')
        · obtain rfl : i = j := by omega
          exact helem3
      · omega
  · have hj1 : j + 1 = nOf m := by leaf_nat hc3 [hL.rbp, hL.r13, BitVec.toNat_add]
    have hk3 := hm3.kept hwf2
    have hb40 : (B m + BitVec.ofNat 64 40).toNat = (B m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
    have hf3 : SameOutside st.data.dmem st3.data.dmem (X1 m pb j) := by
      unfold Apart at a1 a2
      refine (hm3.sameOutside_within hwf2 rww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only at h1 h2
        exact .inl (by rw [inRange_iff (by omega), hb40]; omega)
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
    have helem3 := hel.move (Coord.bytes_of_words hel.mapped ((hL.fmap.shift (by omega)).of_kept hk3)
      (ec_copy hpre hL hm3 rr rcp)) hf3 fun a ha _ => hYX a ha
    have hw : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wC.S1.mem 2 o 8).eval (EC m pb j st) := fun o ho =>
      hm3.word hwf2 (r := 2) (sz := 24) (by rw [rr]; rfl) rfl ho
    have hw0 : word st3.data.dmem (outOf m) = BitVec.ofNat 64 (nOf m) := by
      have h := hw 0 (by decide)
      rw [r0, add_ofNat_zero] at h
      rw [h]
      show (EC m pb j st).load 0 24 8 = _
      rw [load_eq (r := 0) rfl hkm (by decide)]
      exact hL.w24
    have hw8 : word st3.data.dmem (outOf m + 8#64) = pb := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hw 8 (by decide), r8]
      show (EC m pb j st).load 0 32 8 = pb
      rw [load_eq (r := 0) rfl hkm (by decide)]
      exact hL.w32
    have hw16 : word st3.data.dmem (outOf m + 16#64) = BitVec.ofNat 64 (nOf m) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hw 16 (by decide), r16]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL.rbp, ← BitVec.ofNat_add, hj1]
    have hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = m.regs.get64 r :=
      exit_saved hm3 rfl hkm rpo (fun p hp => ?_) (fun q hq hn => absurd ?_ hn)
    · refine .done _ (.inr ⟨exit_ret (r := 0) rfl hkm (o := 128) (by decide) (hL.cf.word_at (by simp [ws])) hpc3,
        exit_rsp hm3 rfl rsp1 (k := 136) (by rw [← bk m, BitVec.add_assoc]; congr 1), hw0, hw16, ?_,
        (hL.frame.trans hf3).mono fun a h => ?_, hsv, hk.trans hk3, hm3.df.trans hL.cf.df⟩)
      · rw [hw8]
        refine ⟨fun h => absurd h (by omega), hL.fnw, hL.fy, hL.fmap.of_kept hk3, fun i hi => ?_⟩
        rcases Nat.lt_or_ge i j with hij | hij
        · exact (hL.done i hi hij).congr hf3 (fun a ha _ => hYX a ha) (hTop i hij)
        · obtain rfl : i = j := by omega
          exact helem3
      · rcases h with h | h
        · unfold Wl at h
          rcases h with h | h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · unfold X1 at h
          rcases h with h | h | h
          · exact .inr (.inl (inF hpre h (by decide) (by decide)))
          · exact .inr (.inr (.inr (ec_fresh hpre hL h)))
          · exact .inl h
    · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hL.cf.word_at (by simp [ws])⟩
    · have h := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]

end

end X86.Pilot.FI3
