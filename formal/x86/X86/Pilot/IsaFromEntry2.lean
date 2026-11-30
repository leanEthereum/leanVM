module

public import X86.Pilot.IsaFromEntry

/-!
# `Program::from`: back from `vec![0u64; 16 n]` to the first head

`w19` from `AtF`: `compiled` and `prog`'s end saved, the instruction loop's head at instruction 0 (`AtH`), `stacked`
all zeros (`curF0`). `entry`: `Steps.entry`.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From

@[expose] public section

section
variable [XHost]

/-- Nothing stored yet: `stacked` is zero. -/
theorem curF0 (m : MachineData) (i : Nat) : curF m 0 0 i = 0 := by
  unfold curF
  by_cases h : i % nOf m < 0 ∨ (i % nOf m = 0 ∧ i / nOf m < 3 + 0)
  · simp only [h, ite_true]
    unfold stv
    have h3 : ¬(3 ≤ i / nOf m ∧ i / nOf m < 16) := by omega
    simp only [h3, ite_false]
  · simp only [h, ite_false]

end

section
variable [AllocModel] [XHost]

/-- **Back from `vec![0u64; 16 n]` to the first head.** -/
theorem fromF {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {P : BitVec 64} {st : MachineState}
    (hA : AtF k m P st) : Eventually (stepX) (fun st' => AtH k m P 0 st') st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have b16 := g.b16
  have hn := hpre.nLe
  have hn0 := n_pos hpre
  have ck := hpre.comp.k
  have cn := hpre.comp.nw
  unfold Apart at ck
  unfold NoWrap at cn
  have hk := hA.cf.kept
  obtain ⟨fM, fN, fG⟩ := Pre.fr0 hpre hk
  have fN' := fN
  unfold NoWrap at fN'
  have cM : Mapped st.data.dmem (compOf m) 24 := (hpre.comp.map.mono (by decide)).of_kept hk
  have cN : NoWrap (compOf m) 24 := hpre.comp.nw.mono (by decide)
  let E := Env.ofMachine st.data [(B G m, 464), (compOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨cM, cN⟩] [hK, hB, h0, ck]
  have hbx : st.data.regs.get64 .rbx = compOf m := hA.rbx
  have hm : Match E S19 st.data := by match_with using [S19] [hA.rsp, hbx, hA.r15] [b16, hB, h0]
  ok_split w19_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  have hcw : ∀ o, o + 8 ≤ 104 → _root_.X86.word st.data.dmem (compOf m + BitVec.ofNat 64 o) =
      _root_.X86.word m.dmem (compOf m + BitVec.ofNat 64 o) := fun o ho =>
    hA.fr.word fun j hj hx => by
      rw [← add_ofNat_add] at hx
      exact src_notX hpre hpre.comp (by omega) hx
  have ld8 : E.load 1 8 8 = progP m := (load_eq (r := 1) rfl cM (by decide)).trans (hcw 8 (by decide))
  have hwd : ∀ p ∈ pushW m ++ [(72, outOf m)] ++ hdrW m P,
      _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 p.1) = p.2 := hA.cf.words
  have ld0 : ∀ o, o + 8 ≤ 464 → E.load 0 o 8 = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM ho
  have r12 : E.regs .r12 = BitVec.ofNat 64 (nOf m) := hA.r12
  refine walk_then hp w19' hwf ⟨trivial, trivial⟩ hA.ip hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hf1 := frR hm1 hwf c9 (r := 0) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hbase : ∀ i < size, ¬(∃ p ∈ [((0 : Nat), (120 : Nat), (136 : Nat))],
      (B G m).toNat + p.2.1 ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < (B G m).toNat + p.2.2) := fun i hi hx => by
    have := inLim (lo := 120) (hi := 136) (by decide) hx
    have b0 := base_nw (self := ‹AllocModel›)
    have fG' := fG
    unfold NoWrap at b0
    unfold Apart at fG'
    rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
    omega_only [this, fG', hi]
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 hbase
  have hnone : ∀ i < 128 * nOf m, ¬(∃ p ∈ [((0 : Nat), (120 : Nat), (136 : Nat))],
      (B G m).toNat + p.2.1 ≤ (P + BitVec.ofNat 64 i).toNat ∧
        (P + BitVec.ofNat 64 i).toNat < (B G m).toNat + p.2.2) := fun i hi hx => by
    have := inLim (lo := 120) (hi := 136) (by decide) hx
    have hq : P + BitVec.ofNat 64 i = B G m + BitVec.ofNat 64 ((P + BitVec.ofNat 64 i).toNat - (B G m).toNat) := by
      generalize P + BitVec.ofNat 64 i = x at this ⊢
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega_only [this, fN'])]
      omega_only [this]
    have h1 := hA.fresh.2.1 i hi
    have h2 := (Pre.fr0 hpre (Kept.refl m.dmem)).1 _ (show (P + BitVec.ofNat 64 i).toNat - (B G m).toNat < 464 by
      omega_only [this])
    rw [← hq, h1] at h2
    exact absurd h2 (by decide)
  refine ⟨hpc1, hn0, (reg_of hm1 c5).trans (eval_ptr rfl 16),
    (reg_all hm1 c6 (q := .r12) (by simp)).trans hA.r12, ?_, ?_, ?_, ?_, ⟨⟨fun p hp => ?_, hm1.df.trans hA.cf.df,
    hk.trans hk1⟩, (hA.fr.trans hf1).mono fun q hq => hq.elim id fun hq => .inl ?_, hA.p0,
    ⟨hA.fresh.1, hA.fresh.2.1, hA.fresh.2.2.1.of_kept hk1, hA.fresh.2.2.2⟩, by rw [hlv]; exact hA.lvP,
    fun i hi => ?_, fun q hq => by rw [hlv]; exact hA.lv q hq⟩⟩
  · refine (reg_of hm1 c1).trans ?_
    show E.load 1 8 8 = progP m + BitVec.ofNat 64 (40 * 0)
    rw [ld8, Nat.mul_zero, BitVec.add_zero]
  · refine (reg_of hm1 c2).trans ?_
    show E.load 0 264 8 = P
    rw [ld0 264 (by decide)]
    exact hwd (264, P) (by simp [hdrW])
  · refine (reg_of hm1 c3).trans ?_
    show E.load 0 272 8 = _
    rw [ld0 272 (by decide)]
    exact hwd (272, BitVec.ofNat 64 (16 * nOf m)) (by simp [hdrW])
  · refine (reg_of hm1 c4).trans ?_
    show BinOp.apply .add .W64 (E.regs .r12) (BinOp.apply .mul .W64 (E.regs .r12) (BitVec.ofNat 64 2)) = _
    rw [r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
    congr 1
    omega_only []
  · have hw : ∀ o, o + 8 ≤ 464 → (o + 8 ≤ 120 ∨ 136 ≤ o) →
        _root_.X86.word st1.data.dmem (B G m + BitVec.ofNat 64 o) =
          _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 o) := fun o ho ho' =>
      keepW hf1 (by omega_only [fN', ho]) fun q ⟨p, hp, q1, q2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at q1 q2
        omega_only [q1, q2, ho']
    have hm1w : ∀ o, o + 8 ≤ 464 → _root_.X86.word st1.data.dmem (B G m + BitVec.ofNat 64 o) =
        (loadSym w19.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 464) (by rw [c10]; rfl) rfl ho
    simp only [ws1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | hp | hp | hp) | hp
    · have ho : 408 ≤ p.1 ∧ p.1 + 8 ≤ 464 := by
        simp only [pushW, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hw _ ho.2 (.inr (by omega_only [ho]))]
      exact hwd p (List.mem_append_left _ (List.mem_append_left _ hp))
    · subst hp
      rw [hw 72 (by decide) (.inl (by decide))]
      exact hwd (72, outOf m) (List.mem_append_left _ (List.mem_append_right _ (.head _)))
    · subst hp
      rw [hm1w 120 (by decide), c7]
      exact (eval_ptr rfl 0).trans (BitVec.add_zero _)
    · subst hp
      rw [hm1w 128 (by decide), c8]
      show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.regs .r12)
        (BinOp.apply .mul .W64 (E.regs .r12) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) =
          progP m + BitVec.ofNat 64 (40 * nOf m)
      rw [ld8, r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat]
      congr 2
      omega_only []
    · have ho : 256 ≤ p.1 ∧ p.1 + 8 ≤ 280 := by
        simp only [hdrW, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp
      rw [hw _ (by omega_only [ho]) (.inr (by omega_only [ho]))]
      exact hwd p (List.mem_append_right _ hp)
  · obtain ⟨p, hp, q1, q2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at q1 q2
    rw [inK_iff hpre]
    omega_only [q1, q2, hK, hB, h0]
  · rw [curF0, hf1.word fun j hj hx => by
      rw [← add_ofNat_add] at hx
      exact hnone _ (by omega_only [hi, hj]) hx]
    exact hA.zero i hi

/-- **`Steps.entry`.** -/
theorem entry {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post)
    (m : MachineData) (hpre : Pre m) : Eventually (stepX) (fun st => ∃ P, AtH k m P 0 st) ⟨m, Host.addrOf k⟩ :=
  Eventually.bind (toF hp hfe hpre) fun _ ⟨P, h⟩ => Eventually.mono (fromF hp hpre h) fun _ h' => ⟨P, h'⟩

end

end

end X86.Pilot.IsaFrom
