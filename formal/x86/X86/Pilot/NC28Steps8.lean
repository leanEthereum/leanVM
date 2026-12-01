module

public import X86.Pilot.NC28Steps7

/-!
# `Dense::table`'s pool task (`New_call_28`): a chunk's head

From a chunk's head: the slices' length checks (refuted by `chF`, `chW`), the copies of `f`, `g`, `w0`, `w1` and the
weights' pieces, then the first `x_at` (`hstep0`).
-/

namespace X86.Pilot.NC28Steps8

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

/-- A slice's length check passes: `len < c` and `len - c ≤ 7` fail. -/
theorem lchk {L c : Nat} (hL : L < 2 ^ 64) (h : c + 8 ≤ L) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 c) = false ∧
    (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 7) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 7)) =
      false := by
  rw [subB hL (by omega)]
  simp only [CmpOp.apply, low_W64, ult_ofNat hL (show c < 2 ^ 64 by omega),
    ult_ofNat (show L - c < 2 ^ 64 by omega) (show 7 < 2 ^ 64 by omega),
    eqN (show L - c < 2 ^ 64 by omega) (show 7 < 2 ^ 64 by omega), Bool.or_eq_false_iff]
  exact ⟨decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)⟩

/-- Two lanes and a chunk of eight in each, as numbers. -/
theorem geoC {P N X s c F Gl : Nat} (hF : F = P + 16 * X) (hG : Gl = P + 16 * (X + s))
    (h : X + 2 * s ≤ N) (hc : c + 8 ≤ s) :
    P ≤ F ∧ F + 16 * c + 128 ≤ Gl ∧ Gl + 16 * c + 128 ≤ P + 16 * N ∧ 16 * X + 16 * c + 128 ≤ 16 * N ∧
      16 * (X + s) + 16 * c + 128 ≤ 16 * N := by
  subst hF hG
  omega

theorem mul1 (a s : Nat) : (a + 1) * s = a * s + s := by rw [Nat.add_mul, Nat.one_mul]

section
variable [XHostV]

/-- An element's word of a chunk, from the entry's memory. -/
theorem chW {m : MachineData} (hpre : Pre m) {b : Nat} {d : DataMem} (hb : b ≤ eOf m)
    (hf : SameOutside m.dmem d (Wr m b)) {a : BitVec 64} {n : Nat} (hna : NoWrap a n) (hk : Apart a n (T0 m) 3800)
    (ho : Apart a n (outS m) (oN m)) {X c e h : Nat} (hbd : X + 16 * (c + e) + 8 * h + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 X + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 (8 * (2 * e + h))) =
      word m.dmem (a + BitVec.ofNat 64 X + BitVec.ofNat 64 (16 * (c + e) + 8 * h)) := by
  rw [offA (a + BitVec.ofNat 64 X), show 16 * c + 8 * (2 * e + h) = 16 * (c + e) + 8 * h by omega]
  exact rdO hpre hb hf hna hk ho (by omega)

/-- The chunk's environment: the frame, the pushes, chunk `q` of `g`, `f`, `w0`, `w1`. -/
def RC (m : MachineData) (t q : Nat) : List (BitVec 64 × Nat) :=
  [(G m, 3712), (SA m, 56), (lgA m t + BitVec.ofNat 64 (16 * cAt m t q), 128),
    (lfA m t + BitVec.ofNat 64 (16 * cAt m t q), 128), (w0A m t + BitVec.ofNat 64 (16 * cAt m t q), 128),
    (w1A m t + BitVec.ofNat 64 (16 * cAt m t q), 128)]

/-- The chunk's places as numbers. -/
theorem geoR {m : MachineData} (hpre : Pre m) {t q : Nat} (htN : t < nT m) (hq : q < cnt m t) :
    (lfA m t + BitVec.ofNat 64 (16 * cAt m t q)).toNat = (lfA m t).toNat + 16 * cAt m t q ∧
    (lgA m t + BitVec.ofNat 64 (16 * cAt m t q)).toNat = (lgA m t).toNat + 16 * cAt m t q ∧
    (w0A m t + BitVec.ofNat 64 (16 * cAt m t q)).toNat = (w0A m t).toNat + 16 * cAt m t q ∧
    (w1A m t + BitVec.ofNat 64 (16 * cAt m t q)).toNat = (w1A m t).toNat + 16 * cAt m t q ∧
    (coefP m).toNat ≤ (lfA m t).toNat ∧ (lfA m t).toNat + 16 * cAt m t q + 128 ≤ (lgA m t).toNat ∧
    (lgA m t).toNat + 16 * cAt m t q + 128 ≤ (coefP m).toNat + 16 * coefN m ∧
    (wP m).toNat ≤ (w0A m t).toNat ∧ (w0A m t).toNat + 16 * cAt m t q + 128 ≤ (w1A m t).toNat ∧
    (w1A m t).toNat + 16 * cAt m t q + 128 ≤ (wP m).toNat + 16 * wN m ∧
    16 * (2 * mm m t * strd m) + 16 * cAt m t q + 128 ≤ 16 * coefN m ∧
    16 * ((2 * mm m t + 1) * strd m) + 16 * cAt m t q + 128 ≤ 16 * coefN m ∧
    16 * (2 * mm m t * ls m) + 16 * cAt m t q + 128 ≤ 16 * wN m ∧
    16 * ((2 * mm m t + 1) * ls m) + 16 * cAt m t q + 128 ≤ 16 * wN m := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lanes hpre htN
  obtain ⟨c1, c2⟩ := chunkB hpre hq
  rw [mul1 (2 * mm m t) (strd m)] at l2 ⊢
  rw [mul1 (2 * mm m t) (ls m)] at l4 ⊢
  rw [Nat.add_mul (2 * mm m t) 2 (strd m)] at l5
  rw [Nat.add_mul (2 * mm m t) 2 (ls m)] at l6
  have nF := hpre.fcNw
  have nW := hpre.wNw
  unfold NoWrap at nF nW
  obtain ⟨f1, f2, f3, f4, f5⟩ := geoC l1 l2 l5 c1
  obtain ⟨w1, w2, w3, w4, w5⟩ := geoC l3 l4 l6 c2
  exact ⟨toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega), f1, f2, f3, w1, w2, w3, f4, f5, w4, w5⟩

theorem envC {m : MachineData} (hpre : Pre m) {t q : Nat} (htN : t < nT m) (hq : q < cnt m t) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (Env.ofMachine d (RC m t q) vars ret).WF := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨tf, tg, t0, t1, f1, f2, f3, w1, w2, w3, -⟩ := geoR hpre htN hq
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have aF := hpre.fcK
  have aW := hpre.wK
  have aFW := hpre.fw
  unfold Apart at aF aW aFW
  have p2 := part_ok hpre.fcMap hpre.fcNw hk (b := lgA m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128)
    (by omega) (by omega)
  have p3 := part_ok hpre.fcMap hpre.fcNw hk (b := lfA m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128)
    (by omega) (by omega)
  have p4 := part_ok hpre.wMap hpre.wNw hk (b := w0A m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128)
    (by omega) (by omega)
  have p5 := part_ok hpre.wMap hpre.wNw hk (b := w1A m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128)
    (by omega) (by omega)
  refine Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hnS⟩, p2, p3, p4, p5, trivial⟩ ?_
  unfold NoWrap at hnG hnS
  simp only [Env.ofMachine_regions, RC]
  pairwise_apart

/-- The chunk's elements, from the entry's memory. -/
theorem rdR {m : MachineData} (hpre : Pre m) {b t q : Nat} {st : MachineState} (hW : Ww m b t st)
    (hq : q < cnt m t) (ret : BitVec 64) {e h : Nat} (he : e < 8) (hh : h < 2) :
    (Sym.load 3 (8 * (2 * e + h)) 8).eval (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) = fW m t q e h ∧
    (Sym.load 2 (8 * (2 * e + h)) 8).eval (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) = gW m t q e h ∧
    (Sym.load 4 (8 * (2 * e + h)) 8).eval (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) = w0W m t q e h ∧
    (Sym.load 5 (8 * (2 * e + h)) 8).eval (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) = w1W m t q e h := by
  have hB := hW.rw.iv.it.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  have hdn := hB.dn.frame
  have htN := tN hpre hB.lt hW.rw.iv.it.lt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b1, b2, b3, b4⟩ := geoR hpre htN hq
  have hwf := envC hpre htN hq hk (fun _ => 0) ret
  have hr : ∀ r A, (RC m t q)[r]? = some (A, 128) →
      (Sym.load r (8 * (2 * e + h)) 8).eval (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) =
        word st.data.dmem (A + BitVec.ofNat 64 (8 * (2 * e + h))) := fun r A hr =>
    load_eq hr (hwf.mapped r A 128 hr) (by omega)
  refine ⟨(hr 3 _ rfl).trans ?_, (hr 2 _ rfl).trans ?_, (hr 4 _ rfl).trans ?_, (hr 5 _ rfl).trans ?_⟩
  · exact chW hpre hb hdn hpre.fcNw hpre.fcK hpre.fcO (by omega)
  · exact chW hpre hb hdn hpre.fcNw hpre.fcK hpre.fcO (by omega)
  · exact chW hpre hb hdn hpre.wNw hpre.wK hpre.wO (by omega)
  · exact chW hpre hb hdn hpre.wNw hpre.wK hpre.wO (by omega)

omit [XHostV] in
theorem c01_ge {i : Nat} (hi : i < 4) : 288 ≤ c0.getD i 0 ∧ 288 ≤ c1.getD i 0 := by
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

theorem ch_keep {m : MachineData} (hpre : Pre m) {t q : Nat} {d d' : DataMem} (h : Ch m t q d)
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (limF m lim)) (h1 : limAv lim 144 160 = true)
    (h2 : limAv lim 992 1504 = true) : Ch m t q d' :=
  ⟨(fwL hpre hf h1 (o := 144) (by decide) (by decide) (by decide)).trans h.w144,
    (fwL hpre hf h1 (o := 152) (by decide) (by decide) (by decide)).trans h.w152,
    fun e he hh hh' => (fwL hpre hf h2 (by omega) (by omega) (by omega)).trans (h.f e he hh hh'),
    fun e he hh hh' => (fwL hpre hf h2 (by omega) (by omega) (by omega)).trans (h.g e he hh hh'),
    fun e he hh hh' => (fwL hpre hf h2 (by omega) (by omega) (by omega)).trans (h.w0 e he hh hh'),
    fun e he hh hh' => (fwL hpre hf h2 (by omega) (by omega) (by omega)).trans (h.w1 e he hh hh')⟩

theorem pc_keep {m : MachineData} (hpre : Pre m) {t q : Nat} {d d' : DataMem} (h : Pc m t q d)
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (limF m lim)) (hav : limAv lim 288 864 = true) :
    Pc m t q d' := by
  refine ⟨fun e he hh hh' => ?_, fun e he hh hh' => ?_⟩
  · have := c01_le (e / 2)
    have := c01_ge (i := e / 2) (by omega)
    exact (fwL hpre hf hav (by omega) (by omega) (by omega)).trans (h.p0 e he hh hh')
  · have := c01_le (e / 2)
    have := c01_ge (i := e / 2) (by omega)
    exact (fwL hpre hf hav (by omega) (by omega) (by omega)).trans (h.p1 e he hh hh')

/-- What the chunk head's copies give. -/
theorem chOf {m : MachineData} (hpre : Pre m) {b t q : Nat} {st : MachineState} (hW : Ww m b t st)
    (hq : q < cnt m t) {ret : BitVec 64} {S : SState} {d : MachineData}
    (hm : Match (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) S d)
    (hrg : S.regions = [3712, 56, 128, 128, 128, 128]) (hblk : blkOk S = true) :
    (∀ e < 8, ∀ h < 2, fw m d.dmem (992 + 16 * e + 8 * h) = fW m t q e h) ∧
    (∀ e < 8, ∀ h < 2, fw m d.dmem (1120 + 16 * e + 8 * h) = gW m t q e h) ∧
    (∀ e < 8, ∀ h < 2, fw m d.dmem (1248 + 16 * e + 8 * h) = w0W m t q e h) ∧
    (∀ e < 8, ∀ h < 2, fw m d.dmem (1376 + 16 * e + 8 * h) = w1W m t q e h) ∧ Pc m t q d.dmem := by
  have hB := hW.rw.iv.it.bk
  have htN := tN hpre hB.lt hW.rw.iv.it.lt
  have hwf := envC hpre htN hq hB.fx.cf.kept (fun _ => 0) ret
  have hw : ∀ o, o + 8 ≤ 3712 → fw m d.dmem o = (loadSym S.mem 0 o 8).eval
      (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) :=
    fun o ho => hm.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hj : ∀ e < 8, ∀ h < 2, _ := fun e (he : e < 8) h (hh : h < 2) =>
    List.all_eq_true.mp hblk (2 * e + h) (List.mem_range.mpr (by omega))
  have hx : ∀ e < 8, ∀ h < 2, ∀ base : Nat, base + 16 * e + 8 * h + 8 ≤ 3712 →
      fw m d.dmem (base + 16 * e + 8 * h) =
        (loadSym S.mem 0 (base + 8 * (2 * e + h)) 8).eval (Env.ofMachine st.data (RC m t q) (fun _ => 0) ret) :=
    fun e _ h _ base hb => by rw [show base + 16 * e + 8 * h = base + 8 * (2 * e + h) by omega]; exact hw _ (by omega)
  have hp : ∀ e < 8, ∀ h < 2, ∀ c : List Nat,
      fw m d.dmem (c.getD (e / 2) 0 + 16 * (e % 2) + 8 * h) =
        fw m d.dmem (c.getD ((2 * e + h) / 4) 0 + 8 * ((2 * e + h) % 4)) := fun e _ h _ c => by
    rw [show (2 * e + h) / 4 = e / 2 by omega, show 8 * ((2 * e + h) % 4) = 16 * (e % 2) + 8 * h by omega,
      Nat.add_assoc]
  refine ⟨fun e he h hh => ?_, fun e he h hh => ?_, fun e he h hh => ?_, fun e he h hh => ?_,
    ⟨fun e he h hh => ?_, fun e he h hh => ?_⟩⟩
  · ok_split (hj e he h hh) with xf xg x0 x1 xp0 xp1
    rw [hx e he h hh 992 (by omega), xf]; exact (rdR hpre hW hq ret he hh).1
  · ok_split (hj e he h hh) with xf xg x0 x1 xp0 xp1
    rw [hx e he h hh 1120 (by omega), xg]; exact (rdR hpre hW hq ret he hh).2.1
  · ok_split (hj e he h hh) with xf xg x0 x1 xp0 xp1
    rw [hx e he h hh 1248 (by omega), x0]; exact (rdR hpre hW hq ret he hh).2.2.1
  · ok_split (hj e he h hh) with xf xg x0 x1 xp0 xp1
    rw [hx e he h hh 1376 (by omega), x1]; exact (rdR hpre hW hq ret he hh).2.2.2
  · ok_split (hj e he h hh) with xf xg x0 x1 xp0 xp1
    have := c01_le ((2 * e + h) / 4)
    rw [hp e he h hh, hw _ (by omega), xp0]; exact (rdR hpre hW hq ret he hh).2.2.1
  · ok_split (hj e he h hh) with xf xg x0 x1 xp0 xp1
    have := c01_le ((2 * e + h) / 4)
    rw [hp e he h hh, hw _ (by omega), xp1]; exact (rdR hpre hW hq ret he hh).2.2.2

end

end

end X86.Pilot.NC28Steps8
