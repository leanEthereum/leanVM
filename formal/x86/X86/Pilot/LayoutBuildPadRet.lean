module

public import X86.Pilot.LayoutBuildPadCall

/-!
# `cpu::layout::build`: `PadOk`

`padRet`: through `Table::padding` from its call (`AtPd`) to `At347`: the padding row's vector at the frame's 392
(capacity `pcap >= TABLE_WIDTHS[t]`, its words `padRow t`), a fresh live buffer joining the turn's. `padding`'s
contract is taken with its registry clause for every entry but the new buffer's (`PadPost`: `Padding.Post` also leaves
the dangling 8 out, which a buffer of `Body` could be). `padOk`: `PadOk` from `padHead` and `padRet`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExtKit
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- `Table::padding`'s postcondition with the registry kept at every entry of data memory but the new buffer's. -/
def PadPost (m m' : MachineData) : Prop :=
  Padding.Post m m' ∧ ∀ q, q ≠ Padding.ptrO m m' → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

/-- **Through `Table::padding`** to `At347`. -/
theorem padRet {D k : Nat} {TP : MachineData → Prop} {V : Vals}
    (hpad : Spec (Labels.label X86.Code.F.Padding.sym) Padding.Pre PadPost) {m : MachineData} {B : Bufs} {t : Nat}
    {st : MachineState} (h : Pre D TP m) (htt : TT D m) (hP : AtPd D V k m B t st) :
    Eventually stepX (fun st' => ∃ Pd pcap, At347 D V k m B t Pd pcap st') st := by
  have hN := nums h
  have hk := hP.bd.cf.kept
  have kp := hP.bd.kp
  have hsp := hP.rsp
  have hdi := hP.rdi
  have t6 := hP.t6
  obtain ⟨-, -, etw, wpos, -, -⟩ := tab_facts t t6
  have hcfx : CallFrame m (F m) (ws m ++ (fws m B ++ LH m B t)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hP.bd.cf.words p) (hP.fw p), hP.bd.cf.df, hk⟩
  have hoffs : ((ws m ++ (fws m B ++ LH m B t)).map Prod.fst).all
      (fun o => decide (16 ≤ o ∧ (o + 8 ≤ 392 ∨ 416 ≤ o) ∧ o ≤ 744)) = true := by
    simp [ws, fws, LH]
  have hoff : ∀ p ∈ ws m ++ (fws m B ++ LH m B t), 16 ≤ p.1 ∧ (p.1 + 8 ≤ 392 ∨ 416 ≤ p.1) ∧ p.1 ≤ 744 :=
    fun p hp => by simpa using List.all_eq_true.mp hoffs p.1 (List.mem_map_of_mem hp)
  refine CallFrame.step (env := Env.ofMachine st.data [] (fun _ => 0) 0) hcfx ⟨hP.pc, hP.ret⟩ hpad
    (padPre h htt hP) (X := padX st.data) (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩)
    (fun p hp j hj => frameP h hsp hdi hk (hoff p hp) hj) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hw16, hnle, hc8, hfr, hwd, -, hsame, hsv⟩ := hq.1
  have hnO : Padding.nOf st.data = twid t := by
    unfold Padding.nOf Padding.tOf
    rw [hP.rsi, BitVec.toNat_ofNat, show t % 2 ^ 64 % 256 = t by omega, etw]
    rfl
  have htO : Padding.tOf st.data = t := by
    unfold Padding.tOf
    rw [hP.rsi, BitVec.toNat_ofNat]
    omega
  rw [hnO] at hnle hwd hw16
  have hcap0 : Padding.capO st.data st2.data ≠ 0 := by omega
  obtain ⟨hP0, hF2, hl2⟩ := hfr hcap0
  have eO : Padding.outOf st.data = F m + 392#64 := hdi
  have hX := padX_body h hsp hdi
  have hkd : Kept st.data.dmem st2.data.dmem := hsv.2.1
  -- A buffer of `Body` is not the new one.
  have bNe : ∀ {b : BitVec 64} {n : Nat}, Own m st.data.dmem b n → n ≠ 0 →
      b ≠ Padding.ptrO st.data st2.data := fun bO hn e => by
    obtain ⟨-, -, bm, -, -, -⟩ := bO.2 hn
    have h1 := bm 0 (by omega)
    have h2 := hF2.2.1 0 (by omega)
    rw [BitVec.add_zero] at h1 h2
    rw [e, h2] at h1
    exact absurd h1 (by decide)
  have lvK : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq' =>
    hq.2 q (fun e => by
      subst e
      have h2 := hF2.2.1 0 (by omega)
      rw [BitVec.add_zero] at h2
      rw [h2] at hq'
      exact absurd hq' (by decide)) hq'
  have kp2 : Keep D m st2.data.dmem := ⟨(kp.fr.trans hsame).mono fun a ha => ha.elim id fun hx => by
      rcases padX_in h hsp hdi hk hx with (h0 | h0) | h0 | h0
      · exact .inl (b0W h h0)
      · exact .inl h0
      · exact .inr (.inl h0)
      · exact .inr (.inr h0), fun q hq' => (lvK q (hk q hq')).trans (kp.lv q hq')⟩
  have bd2 := Body.keep h hP.bd ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩ hkd
    hsame hX (fun b hb hn => by
      have bO := hP.bd.own b hb
      obtain ⟨-, -, bm, -, -, -⟩ := bO.2 hn
      have := bm 0 (by omega)
      rw [BitVec.add_zero] at this
      exact lvK _ this) kp2
  have oO := hP.bd.own' (p := B.O) (n := 200 * nrows m) (by simp [Bufs.list])
  have qO := hP.bd.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hP.bd.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have hpc := hP.bd.pc
  have out2 := OutAt.keep hP.out fun i hi => oO.word hsame hX (i := i) hi
  have cols2 := ColsP.keep h hP.cols (fun j hj => qO.word hsame hX (i := j) (by omega))
    (fun x hx => pO.word hsame hX (i := x) (by omega))
  -- The frame's bytes.
  have fbyte : ∀ o j, 16 ≤ o → o + 8 ≤ 392 → j < 8 →
      st2.data.dmem.get? (F m + BitVec.ofNat 64 (o + j)) = st.data.dmem.get? (F m + BitVec.ofNat 64 (o + j)) :=
    fun o j h1 h2 hj => by
      rw [← addr_add]
      exact hsame _ (frameP h hsp hdi hk ⟨h1, .inl h2, by omega⟩ hj)
  have ord2 : (∀ i < 6, st2.data.dmem.get? (F m + BitVec.ofNat 64 (152 + i)) = some (UInt8.ofNat i)) ∧
      ∀ i < 4, st2.data.dmem.get? (F m + BitVec.ofNat 64 (132 + i)) = some (UInt8.ofNat i) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [fbyte 152 i (by decide) (by decide) (by omega)]
      exact hP.order.1 i hi
    · rw [show 132 + i = 128 + (4 + i) by omega, fbyte 128 (4 + i) (by decide) (by decide) (by omega),
        show 128 + (4 + i) = 132 + i by omega]
      exact hP.order.2 i hi
  have tb2 : st2.data.dmem.get? (F m + BitVec.ofNat 64 120) = some (UInt8.ofNat t) := by
    have := fbyte 120 0 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at this
    rw [this]
    exact hP.tb
  -- The padding row's buffer.
  have xo : Own m st2.data.dmem (Padding.ptrO st.data st2.data) (8 * Padding.capO st.data st2.data) := by
    refine ⟨fun h0 => absurd (by omega) hcap0, fun _ => ⟨hP0, by rw [Nat.mul_comm]; exact hl2,
      by rw [Nat.mul_comm]; exact hF2.2.2.1, by rw [Nat.mul_comm]; exact hF2.1, by rw [Nat.mul_comm]; exact hF2.2.2.2,
      fun i hi => ?_⟩⟩
    rcases hm : m.dmem.get? (Padding.ptrO st.data st2.data + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk _ (by rw [hm]; rfl)
      rw [hF2.2.1 i (by omega)] at this
      exact absurd this (by decide)
  have xd : Disj (B.list m ++ [(Padding.ptrO st.data st2.data, 8 * Padding.capO st.data st2.data)]) := by
    refine List.pairwise_append.mpr ⟨hP.bd.dj, List.pairwise_singleton _ _, fun a ha b hb h1 _ => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨-, -, am, anw, -, -⟩ := (hP.bd.own a ha).2 h1
    rw [show 8 * Padding.capO st.data st2.data = Padding.capO st.data st2.data * 8 by omega]
    exact (AllocZeroed.fresh_apart hF2 (by omega) am (by omega) anw).symm
  have fw2 : WordsAt st2.data.dmem (F m) (fws m B ++ LT m t (Padding.ptrO st.data st2.data)
      (Padding.capO st.data st2.data) ++ [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)),
        (72, BitVec.ofNat 64 (twid t))]) := by
    have lh : ∀ p ∈ LH m B t, word st2.data.dmem (F m + BitVec.ofNat 64 p.1) = p.2 := fun p hp =>
      hcf2.words p (List.mem_append_right _ (List.mem_append_right _ hp))
    intro p hp
    simp only [List.mem_append, LT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | hp) | hp
    · exact hcf2.words p (List.mem_append_right _ (List.mem_append_left _ hp))
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact lh _ (by simp [LH])
      · exact lh _ (by simp [LH])
      · exact lh _ (by simp [LH])
      · exact lh _ (by simp [LH])
      · exact lh _ (by simp [LH])
      · exact lh _ (by simp [LH])
      · show word st2.data.dmem (F m + BitVec.ofNat 64 392) =
          BitVec.ofNat 64 (capW st2.data.dmem (Padding.outOf st.data))
        rw [eO, capW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show word st2.data.dmem (F m + BitVec.ofNat 64 400) = ptrW st2.data.dmem (Padding.outOf st.data)
        rw [eO, ptrW, BitVec.add_assoc, ← BitVec.ofNat_add]
      · rw [show F m + BitVec.ofNat 64 408 = Padding.outOf st.data + BitVec.ofNat 64 16 by
          rw [eO, BitVec.add_assoc, ← BitVec.ofNat_add], hw16]
    · rcases hp with rfl | rfl
      · exact lh _ (by simp [LH])
      · exact lh _ (by simp [LH])
  refine .done _ ⟨Padding.ptrO st.data st2.data, Padding.capO st.data st2.data, hpc2,
    hsp2.trans (by rw [hsp]; exact fB hN), (hcs2 .rbx rfl).trans hP.rbx, (hcs2 .rbp rfl).trans hP.rbp,
    (hcs2 .r12 rfl).trans hP.r12, (hcs2 .r13 rfl).trans hP.r13, (hcs2 .r14 rfl).trans hP.r14,
    ⟨t6, fw2, ord2, tb2, out2, cols2, bd2, ⟨by omega, hc8⟩, fun i hi => ?_, fun b hb => ?_, ?_⟩⟩
  · rw [hwd i hi]
    unfold Padding.rowV padRow
    rw [htO]
  · rw [List.mem_singleton] at hb
    subst hb
    exact xo
  · exact xd

/-- **`PadOk`**. -/
theorem padOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hpad : Spec (Labels.label X86.Code.F.Padding.sym) Padding.Pre PadPost) (htt : ∀ m, TP m → TT D m) :
    PadOk D TP V k := fun m _ _ _ h hA =>
  (padHead hp h (htt m h.tp) hA).bind fun _ h' => padRet hpad h (htt m h.tp) h'

end

end

end X86.Pilot.LayoutBuild
