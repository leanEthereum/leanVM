module

public import X86.Pilot.NC28Steps6

/-!
# `Dense::table`'s pool task (`New_call_28`): a chunk's geometry, `x_at`'s call

The lanes, the weights' rows and a chunk as numbers (`lanes`, `chunkB`), `x_at`'s result read from the entry's memory
(`xAt2_congr`), and one `x_at` call of a chunk's turn (`xcall`).
-/

namespace X86.Pilot.NC28Steps7

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6
open X86.Pilot.XmulXAtF128 (xAt2 hAt2)
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

theorem offA (a : BitVec 64) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `x_at`'s result depends only on the slice's words and `CONSTANTS`' scales. -/
theorem xAt2_congr {d d' : DataMem} {P T c : BitVec 64} {len : Nat}
    (hP : ∀ o, o + 8 ≤ 16 * len → word d' (P + BitVec.ofNat 64 o) = word d (P + BitVec.ofNat 64 o))
    (hT : ∀ j < 64, word d' (T + BitVec.ofNat 64 (1024 + 8 * j)) = word d (T + BitVec.ofNat 64 (1024 + 8 * j))) :
    xAt2 d' P len T c = xAt2 d P len T c := by
  have hh : ∀ i, hAt2 d' P len i = hAt2 d P len i := fun i => by
    unfold hAt2
    by_cases hi : i < len
    · simp only [hi, ↓reduceIte]
      rw [hP _ (by omega), hP _ (by omega)]
    · simp only [hi, ↓reduceIte]
  unfold xAt2
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, hh, hT _ (XmulXAt.ctz_lt hc)]

theorem c01_le (i : Nat) : c0.getD i 0 ≤ 832 ∧ c1.getD i 0 ≤ 832 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | i + 4 => simp [c0, c1]

theorem addL {g c X s : Nat} (hg : g + 16 * c ≤ 2 ^ 64) (hgl : g < 2 ^ 64) (h : X + 2 * s ≤ c)
    (hX : s = 0 → X = 0) : g + 16 * X < 2 ^ 64 ∧ g + 16 * (X + s) < 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · have := hX h0
    subst h0
    omega
  · omega

section
variable [XHostV]

/-- The lanes and the weights' rows as numbers. -/
theorem lanes {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < nT m) :
    (lfA m t).toNat = (coefP m).toNat + 16 * (2 * mm m t * strd m) ∧
    (lgA m t).toNat = (coefP m).toNat + 16 * ((2 * mm m t + 1) * strd m) ∧
    (w0A m t).toNat = (wP m).toNat + 16 * (2 * mm m t * ls m) ∧
    (w1A m t).toNat = (wP m).toNat + 16 * ((2 * mm m t + 1) * ls m) ∧
    (2 * mm m t + 2) * strd m ≤ coefN m ∧ (2 * mm m t + 2) * ls m ≤ wN m := by
  have hF : (2 * mm m t + 2) * strd m ≤ coefN m := hpre.rowF t ht
  have hW : (2 * mm m t + 2) * ls m ≤ wN m := hpre.rowW t ht
  have nF := hpre.fcNw
  have nW := hpre.wNw
  unfold NoWrap at nF nW
  have k1 : 2 * mm m t * strd m + 2 * strd m ≤ coefN m := Nat.add_mul (2 * mm m t) 2 (strd m) ▸ hF
  have k2 : 2 * mm m t * ls m + 2 * ls m ≤ wN m := Nat.add_mul (2 * mm m t) 2 (ls m) ▸ hW
  refine ⟨toNat_add_ofNat _ _ ?_, toNat_add_ofNat _ _ ?_, toNat_add_ofNat _ _ ?_, toNat_add_ofNat _ _ ?_, hF, hW⟩
  · exact (addL nF (coefP m).isLt k1 fun h => by rw [h, Nat.mul_zero]).1
  · rw [Nat.add_mul, Nat.one_mul]; exact (addL nF (coefP m).isLt k1 fun h => by rw [h, Nat.mul_zero]).2
  · exact (addL nW (wP m).isLt k2 fun h => by rw [h, Nat.mul_zero]).1
  · rw [Nat.add_mul, Nat.one_mul]; exact (addL nW (wP m).isLt k2 fun h => by rw [h, Nat.mul_zero]).2

/-- A chunk of eight below `low`: within a lane and a row. -/
theorem chunkB {m : MachineData} (hpre : Pre m) {t q : Nat} (hq : q < cnt m t) :
    cAt m t q + 8 ≤ strd m ∧ cAt m t q + 8 ≤ ls m := by
  have h1 : hiC m t ≤ low m := Nat.min_le_right _ _
  have h2 := hpre.chF
  have h3 := hpre.chW
  unfold cnt at hq
  unfold cAt
  omega

/-- A word of the entry's data read through `Dn`'s frame, at an offset from a region's base. -/
theorem rdO {m : MachineData} (hpre : Pre m) {b : Nat} {d : DataMem} (hb : b ≤ eOf m)
    (hf : SameOutside m.dmem d (Wr m b)) {a : BitVec 64} {n : Nat} (hna : NoWrap a n) (hk : Apart a n (T0 m) 3800)
    (ho : Apart a n (outS m) (oN m)) {x o : Nat} (h : x + o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 x + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 x + BitVec.ofNat 64 o) := by
  rw [offA]
  exact rdW hpre hb hf hna hk ho h

/-- **One `x_at` call** of chunk `q`'s turn `j`: its result from the entry's memory, what the step keeps. -/
theorem xcall {k : Nat} (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post) {m : MachineData}
    (hpre : Pre m) {b t q j : Nat} {E : Env} {st1 : MachineState} (hpc : Stop.Ok E k st1 (.call xatL 194))
    (hW : Ww m b t st1) (hq : q < cnt m t) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 120)
    (hdi : st1.data.regs.get64 .rdi = lfA m t) (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (strd m))
    (hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (cAt m t q + j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 194) → rspOf st2.data = G m + BitVec.ofNat 64 128 →
      st2.data.regs.get64 .rax = xW m t q j 0 → st2.data.regs.get64 .rdx = xW m t q j 1 → Ww m b t st2 →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      SameOutside st1.data.dmem st2.data.dmem (limF m [(0, 0, 120)]) → Eventually (stepX) R st2) :
    Eventually (stepX) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hW.rw.iv.it.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have htN := tN hpre hB.lt hW.rw.iv.it.lt
  have hk := hB.fx.cf.kept
  obtain ⟨l1, -, -, -, l5, -⟩ := lanes hpre htN
  obtain ⟨c1, -⟩ := chunkB hpre hq
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have nF := hpre.fcNw
  have nT := hpre.tNw
  have aF := hpre.fcK
  have aT := hpre.tK
  have aFT := hpre.ft
  unfold NoWrap at nF nT hnG
  unfold Apart at aF aT aFT
  have e1 := Nat.add_mul (2 * mm m t) 2 (strd m)
  have hsl : strd m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
  have hlen : XmulXAtF128.lenOf st1.data = strd m := by
    unfold XmulXAtF128.lenOf; rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl]
  have hB1 : XmulXAtF128.B st1.data = G m := by
    unfold XmulXAtF128.B; rw [hsp]; exact BitVec.add_sub_cancel _ _
  have hsl1 : XmulXAtF128.slOf st1.data = lfA m t := hdi
  have hP : XmulXAtF128.Pre st1.data := by
    refine ⟨?_, ?_, hpre.tMap.of_kept hk, hpre.tNw, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, ?_⟩
    · rw [hsl1, hlen]; exact (part_ok hpre.fcMap hpre.fcNw hk (by omega) (by omega)).1
    · rw [hsl1, hlen]; unfold NoWrap; omega
    · rw [hsp, g_add hpre (by decide)]; omega
    · rw [hsp, g_add hpre (by decide)]; omega
    · rw [hB1]; exact mapped_sub hmG hnG (Nat.le_refl _) (by omega)
    · rw [hB1]; unfold NoWrap; omega
    · rw [hsl1, hlen]; unfold Apart; omega
    · rw [hsl1, hlen, hB1]; unfold Apart; omega
    · rw [hB1]; unfold Apart; omega
  have hX : ∀ p, InRange (XmulXAtF128.B st1.data) 120 p → limF m [(0, 0, 120)] p := fun p h => by
    rw [hB1, ← add0 (G m)] at h
    exact inR_limF hpre (by decide) h
  refine CallFrame.step hB.fx.cf hpc hxat hP (X := limF m [(0, 0, 120)])
    (fun d' hq' => ⟨hq'.2.2.1.mono hX, hq'.2.2.2⟩) (ws_notF hpre (by decide))
    fun st2 hpc2 hsp2 hq' hcf2 hcs2 => ?_
  obtain ⟨hax, hdx2, hf2', hsv2⟩ := hq'
  have hf2 := hf2'.mono hX
  have hxe : xAt2 st1.data.dmem (lfA m t) (strd m) XmulXAt.T (BitVec.ofNat 64 (cAt m t q + j)) =
      xAt2 m.dmem (lfA m t) (strd m) XmulXAt.T (BitVec.ofNat 64 (cAt m t q + j)) := by
    refine xAt2_congr (fun o ho => ?_) (fun i hi => ?_)
    · unfold lfA
      exact rdO hpre hb hB.dn.frame hpre.fcNw hpre.fcK hpre.fcO (by omega)
    · exact rdW hpre hb hB.dn.frame hpre.tNw hpre.tK hpre.tO (by omega)
  have hxv : xAt2 st1.data.dmem (XmulXAtF128.slOf st1.data) (XmulXAtF128.lenOf st1.data) XmulXAt.T
      (XmulXAtF128.cOf st1.data) = xAt2 m.dmem (lfA m t) (strd m) XmulXAt.T (BitVec.ofNat 64 (cAt m t q + j)) := by
    unfold XmulXAtF128.slOf XmulXAtF128.cOf
    rw [hlen, hdi, hdx, hxe]
  refine cont st2 hpc2 (by rw [rsp_back hsp hsp2]) (by rw [hax, hxv]; rfl) (by rw [hdx2, hxv]; rfl)
    (ww_keep hpre hf2 (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 hW (by decide) (by decide)) hcs2 hf2

end

end

end X86.Pilot.NC28Steps7
