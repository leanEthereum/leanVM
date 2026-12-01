module

public import X86.Pilot.PSumImg
public import X86.Pilot.PSumFree
public import X86.Pilot.MlFoldDefs

/-!
# `sumcheck::product_sumcheck`: a `fold` call from the body

`fold(out = &frame[104], table, len, width, c)` (`MlFold`'s contract): its precondition from the body's facts
(`foldCall`), its result a vector at 104 in a fresh block (`afterNew` with `H` its header), whose elements are the
model's `foldL` (`foldL_eq`).
-/

namespace X86.Pilot.PSumFoldKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR)

@[expose] public section

/-! ## The model -/

/-- Word `h` of element `i` at `p`. -/
def tw (d : DataMem) (p : BitVec 64) (i h : Nat) : BitVec 64 := word d (p + BitVec.ofNat 64 (16 * i + 8 * h))
/-- Output `q`'s low row index. -/
def lo (w q : Nat) : Nat := 2 * w * (q / w) + q % w

theorem lo_lt {n w q : Nat} (hw : 0 < w) (hq : q < n / (2 * w) * w) : lo w q + w < n := by
  have h1 : q / w < n / (2 * w) := (Nat.div_lt_iff_lt_mul hw).mpr hq
  have h2 : q % w < w := Nat.mod_lt _ hw
  have h3 : 2 * w * (q / w + 1) ≤ 2 * w * (n / (2 * w)) := Nat.mul_le_mul_left _ h1
  have h4 : 2 * w * (n / (2 * w)) ≤ n := Nat.mul_div_le n (2 * w)
  rw [Nat.mul_add, Nat.mul_one] at h3
  unfold lo
  generalize 2 * w * (q / w) = X at h3 ⊢
  generalize 2 * w * (n / (2 * w)) = Y at h3 h4
  omega

theorem elP_len (d : DataMem) (p : BitVec 64) (n : Nat) : (elP d p n).length = n := by
  simp only [elP, List.length_map, List.length_range]

theorem elP_getD {d : DataMem} {p : BitVec 64} {n i : Nat} (hi : i < n) :
    (elP d p n).getD i z0 = (tw d p i 0, tw d p i 1) := by
  simp only [elP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, tw, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

/-- **The fold's elements are the model's.** -/
theorem foldL_eq {d d' : DataMem} {p blk : BitVec 64} {n w : Nat} {c : P} (hw : 0 < w)
    (hD : ∀ q < n / (2 * w) * w,
      word d' (blk + BitVec.ofNat 64 (16 * q)) = (MlFold.interp c.1 c.2 (tw d p (lo w q) 0) (tw d p (lo w q) 1)
        (tw d p (lo w q + w) 0) (tw d p (lo w q + w) 1)).1 ∧
      word d' (blk + BitVec.ofNat 64 (16 * q + 8)) = (MlFold.interp c.1 c.2 (tw d p (lo w q) 0)
        (tw d p (lo w q) 1) (tw d p (lo w q + w) 0) (tw d p (lo w q + w) 1)).2) :
    elP d' blk (n / (2 * w) * w) = foldL (elP d p n) w c := by
  unfold foldL
  rw [elP_len]
  show (List.range (n / (2 * w) * w)).map (fun i => (word d' (blk + BitVec.ofNat 64 (16 * i)),
    word d' (blk + BitVec.ofNat 64 (16 * i + 8)))) = _
  refine List.map_congr_left fun q hq => ?_
  have hq := List.mem_range.mp hq
  have h1 := lo_lt hw hq
  simp only
  rw [elP_getD (i := 2 * w * (q / w) + q % w) (by unfold lo at h1; omega),
    elP_getD (i := 2 * w * (q / w) + q % w + w) h1]
  obtain ⟨e1, e2⟩ := hD q hq
  exact Prod.ext e1 e2

theorem lcpi298 : ((X86.Code.image.find MlFold.tL).map fun p => usizes p.1) = some 16 := by decide +kernel

section
variable [AllocModel] [XHostV]

/-- `fold`'s output header as a number. -/
theorem ov_nat {m : MachineData} (hpre : Pre m) : (oV m).toNat = (rspOf m).toNat - 200 + 104 := fa_nat hpre (by decide)

/-- `fold`'s output header lies in the stack. -/
theorem ov_stack {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (oV m) 24 q) :
    InRange (Stack m).1 (Stack m).2 q := by
  obtain ⟨hsp, hhi, -, -, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  rw [inRange_iff (by rw [ov_nat hpre]; omega), ov_nat hpre] at h
  rw [stack_iff hpre]
  omega

/-- **`fold` called from the body** (RSP 8 below `B`) on the vector `v`'s elements, into the frame at 104. -/
theorem foldCall {k i : Nat} {env : Env}
    (hfo : Spec (Labels.label X86.Code.F.Multilinear_fold_85cb3a14.sym) MlFold.Pre MlFold.Post) {m : MachineData}
    (hpre : Pre m) {st2 : MachineState} {ks : List (BitVec 64)} {v : BitVec 64} {c : P}
    (fr2 : SameOutside m.dmem st2.data.dmem (Wr m)) (ko2 : KeptOut m.dmem st2.data.dmem (Blk0 m))
    (lv2 : LiveK m st2.data.dmem) (ws2 : WordsAt st2.data.dmem (B m) (svWs m ++ rWs m))
    (hmem : Mem m st2.data.dmem ks) (hks : ∀ u ∈ ks, u ∈ hd5 m)
    (hkh : ∀ u ∈ ks, ∀ j < 24, ¬InRange (oV m) 24 (u + BitVec.ofNat 64 j)) (hsv : sV m ∈ ks) (hv : v ∈ ks)
    (hlen : wOf m < lenAt st2.data.dmem v) (hsp : rspOf st2.data = r0 m + BitVec.ofNat 64 8)
    (hdf : st2.data.df = m.df) (hdi : reg st2.data .rdi = oV m) (hsi : reg st2.data .rsi = ptrAt st2.data.dmem v)
    (hdx : reg st2.data .rdx = BitVec.ofNat 64 (lenAt st2.data.dmem v))
    (hcx : reg st2.data .rcx = BitVec.ofNat 64 (wOf m)) (h8 : reg st2.data .r8 = c.1) (h9 : reg st2.data .r9 = c.2)
    (hpc : Stop.Ok env k st2 (.call X86.Code.F.Multilinear_fold_85cb3a14.sym i)) {R : MachineState → Prop}
    (cont : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + i) → rspOf st3.data = B m → st3.data.df = m.df →
      (∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r) →
      NewOut m (oV m, 24) st2.data.dmem st3.data.dmem ks (blkR st3.data.dmem (oV m) 16) →
      Mem m st3.data.dmem (ks ++ [oV m]) →
      vecP st3.data.dmem (oV m) = foldL (vecP st2.data.dmem v) (wOf m) c →
      psAt m st3.data.dmem = psAt m st2.data.dmem → Eventually stepX R st3) : Eventually stepX R st2 := by
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hw1 := hpre.w1
  have hw32 := hpre.w32
  have hV := hmem.vec v hv
  have hle := hV.le
  have hcp := hV.capOk
  have hc : capAt st2.data.dmem v ≠ 0 := by omega
  obtain ⟨-, hlv0, hM0, hN0, hG0, -⟩ := hV.own hc
  have hR : blkR st2.data.dmem v 16 = (ptrAt st2.data.dmem v, capAt st2.data.dmem v * 16) := by
    simp only [blkR, blkAt, hc, ↓reduceIte]
  have hSB : Apart (Stack m).1 (Stack m).2 (ptrAt st2.data.dmem v) (capAt st2.data.dmem v * 16) := by
    have h := (List.pairwise_append.mp hmem.sep).2.2 (Stack m) (by simp [wrL]) _ (List.mem_map_of_mem hv)
    rw [hR] at h
    exact h (by simp [Stack]) (by omega)
  have hSG := hpre.sG
  unfold Apart at hSG hSB
  rw [hs0, hsz0] at hSG hSB
  unfold NoWrap at hN0
  have hs2 : (rspOf st2.data).toNat = (rspOf m).toNat - 208 := by
    rw [hsp, toNat_add_ofNat _ _ (by omega), hr0]; omega
  have hW : (W 144 st2.data).toNat = (rspOf m).toNat - 208 - (stack + 144) := by
    unfold W; rw [toNat_below (by omega), hs2]
  have hov := ov_nat hpre (m := m)
  have hst2 : Mapped st2.data.dmem (Stack m).1 (Stack m).2 := fun j hj =>
    ko2 _ (notBlk0 hpre (r := Stack m) (by simp [wrL]) (inRange_add hpre.sN hj)) (hpre.sM j hj)
  have tb := hpre.tbls MlFold.tL (by simp)
  have hTS : Apart MlFold.T 16 (Stack m).1 (Stack m).2 :=
    ADEqT.apart_img lcpi298 (by decide) (by decide) hpre.imgSep (r := Stack m) (by simp [wrL]) hpre.sN
      (by rw [hsz0]; omega)
  unfold Apart at hTS
  rw [hs0, hsz0] at hTS
  have hwm : MlFold.wOf st2.data = wOf m := by
    unfold MlFold.wOf; rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnm : MlFold.nOf st2.data = lenAt st2.data.dmem v := by
    unfold MlFold.nOf; rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lenAt; exact BitVec.isLt _)]
  have hto : MlFold.tabOf st2.data = ptrAt st2.data.dmem v := hsi
  have hoo : MlFold.outOf st2.data = oV m := hdi
  have hP : MlFold.Pre st2.data := by
    refine ⟨⟨by omega, stack_part hpre hst2 (by rw [hW, hs0]; omega) (by rw [hW, hs0, hsz0]; omega),
      by unfold NoWrap; rw [hW]; omega, by unfold Apart; rw [hW]; omega, hdf.trans hpre.df⟩,
      PSumImg.img_at hpre fr2, by rw [hwm]; exact hw1, by rw [hwm]; exact hw32, by rw [hnm]; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tb.1, tb.2.1, ?_, tb.2.2⟩
    · rw [hto, hnm]; exact hM0.mono (by omega)
    · rw [hto, hnm]; unfold NoWrap; omega
    · rw [hto, hnm]; unfold Apart; rw [hW]; omega
    · rw [hto, hnm]; exact hG0.mono (by omega) (Nat.le_refl _)
    · rw [hoo]; exact stack_part hpre hst2 (by rw [hov, hs0]; omega) (by rw [hov, hs0, hsz0]; omega)
    · rw [hoo]; unfold NoWrap; rw [hov]; omega
    · rw [hoo]; unfold Apart; rw [hov, hW]; omega
    · rw [hoo]; unfold Apart; rw [hov]; omega
    · rw [hoo, hto, hnm]; unfold Apart; rw [hov]; omega
    · unfold Apart; rw [hW]; omega
  refine call_leaf hpc hfo hP fun st3 hpc3 hsp3 hq => ?_
  obtain ⟨hc3, hl3, heap, done, frame, saved⟩ := hq
  rw [hoo] at hc3 hl3 heap done frame
  have hcpv : (MlFold.capOf st2.data) = lenAt st2.data.dmem v / 2 := by rw [MlFold.capOf, hnm]
  have hcap3 : capAt st3.data.dmem (oV m) = (MlFold.capOf st2.data) := by
    unfold capAt; rw [hc3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlo : MlFold.lenOf st2.data = lenAt st2.data.dmem v / (2 * wOf m) * wOf m := by
    unfold MlFold.lenOf MlFold.pairsOf; rw [hnm, hwm]
  have hlc : lenAt st2.data.dmem v / (2 * wOf m) * wOf m ≤ (MlFold.capOf st2.data) := by
    have h1 : lenAt st2.data.dmem v / (2 * wOf m) * (2 * wOf m) ≤ lenAt st2.data.dmem v := Nat.div_mul_le_self _ _
    rw [show lenAt st2.data.dmem v / (2 * wOf m) * (2 * wOf m) = lenAt st2.data.dmem v / (2 * wOf m) * wOf m * 2 by
      rw [Nat.mul_comm 2, Nat.mul_assoc]] at h1
    rw [hcpv]
    generalize lenAt st2.data.dmem v / (2 * wOf m) * wOf m = X at h1 ⊢
    omega
  have hlen3 : lenAt st3.data.dmem (oV m) = lenAt st2.data.dmem v / (2 * wOf m) * wOf m := by
    show (word st3.data.dmem (oV m + BitVec.ofNat 64 16)).toNat = _
    rw [hl3, BitVec.toNat_ofNat, hlo, Nat.mod_eq_of_lt (by omega)]
  have hoM : Mapped st2.data.dmem (oV m) 24 :=
    stack_part hpre hst2 (by rw [hov, hs0]; omega) (by rw [hov, hs0, hsz0]; omega)
  have hoN : NoWrap (oV m) 24 := by unfold NoWrap; rw [hov]; omega
  -- the new vector
  have hV3 : VecAt st3.data.dmem (oV m) 16 := by
    refine ⟨by rw [hlen3, hcap3]; exact hlc, by rw [hcap3]; omega, fun h0 => ?_⟩
    rw [hcap3] at h0 ⊢
    obtain ⟨b1, -, b3, b4⟩ := heap.h1 h0
    obtain ⟨f1, f2, f3, f4⟩ := b3
    rw [Nat.mul_comm 16] at f1 f3 f4 b4
    refine ⟨b1, b4.1, f3, f1, f4, apart_of_out f1 (by omega) (by decide) fun j hj hin => ?_⟩
    obtain ⟨t, ht, he⟩ := inOff hin
    have := hoM j hj
    have h2 : st2.data.dmem.get? (ptrAt st3.data.dmem (oV m) + BitVec.ofNat 64 t) = none := f2 t (by omega)
    rw [he, h2] at this
    exact absurd this (by simp)
  have hnw : blkR st3.data.dmem (oV m) 16 = if MlFold.capOf st2.data = 0 then (ptrAt st3.data.dmem (oV m), 0)
      else (ptrAt st3.data.dmem (oV m), MlFold.capOf st2.data * 16) := by
    simp only [blkR, blkAt, hcap3]; split <;> rfl
  have o : NewOut m (oV m, 24) st2.data.dmem st3.data.dmem ks (blkR st3.data.dmem (oV m) 16) := by
    refine afterNew (ol := []) hpre fr2 ko2 lv2 ws2 (by rw [List.append_nil]; exact hmem) hks (frame.mono fun q h => ?_)
      (fun q h => ⟨0, by decide, Stack m, rfl, ov_stack hpre h⟩) (fun o ho h => ?_) hkh (fun q _ _ h2 => ?_)
      (KeptOut.of_kept saved.2.1 _) (fun j hj _ => ?_) (fun h0 => ?_)
    · rcases h with h | h | h | h
      · exact .inr (.inl h)
      · refine .inr (.inr (.inr (.inl ?_)))
        rw [hnw]
        by_cases h0 : (MlFold.capOf st2.data) = 0
        · rw [h0] at h; unfold InRange at h; omega
        · simp only [h0, ↓reduceIte]; rw [Nat.mul_comm] at h; exact h
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · refine .inl ?_
        have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs0
        rw [Blw, inRange_iff (by rw [hw]; omega), hw]
        rw [inRange_iff (by rw [hW]; omega), hW] at h
        omega
    · rw [inRange_iff hoN, fa_nat hpre (by omega), hov] at h
      omega
    · by_cases h0 : (MlFold.capOf st2.data) = 0
      · exact (heap.h0 h0).2 q
      · obtain ⟨-, -, -, b4⟩ := heap.h1 h0
        refine b4.2 q (h2 ?_)
        rw [hnw]; simp only [h0, ↓reduceIte]; omega
    · have h0 : (MlFold.capOf st2.data) ≠ 0 := by
        intro h0; rw [hnw] at hj; simp only [h0, ↓reduceIte] at hj; omega
      obtain ⟨-, -, b3, -⟩ := heap.h1 h0
      rw [hnw] at hj ⊢
      simp only [h0, ↓reduceIte] at hj ⊢
      exact b3.2.1 j (by omega)
    · have h0' : MlFold.capOf st2.data ≠ 0 := by
        intro e; rw [hnw] at h0; simp only [e, ↓reduceIte] at h0; exact h0 rfl
      obtain ⟨-, -, b3, -⟩ := heap.h1 h0'
      rw [hnw]
      simp only [h0', ↓reduceIte]
      rw [Nat.mul_comm]
      exact ⟨b3.1, b3.2.2.2⟩
  have psK := o.psKeep hpre fr2 (fun j hj h => ps_out hpre hj (ov_stack hpre h)) hsv (hmem.vec _ hsv)
  have mem3 := memNew o hV3 rfl ⟨(o.vec _ hsv).1, o.mkv⟩ (psK.2.1.trans hmem.ground)
    (by rw [psK.2.2]; exact hmem.n4)
  refine cont st3 hpc3 (by rw [hsp3, hsp, b_r0, BitVec.add_assoc]; rfl) (saved.2.2.trans hdf) saved.1 o mem3 ?_
    psK.1
  show elP st3.data.dmem (ptrAt st3.data.dmem (oV m)) (lenAt st3.data.dmem (oV m)) =
    foldL (elP st2.data.dmem (ptrAt st2.data.dmem v) (lenAt st2.data.dmem v)) (wOf m) c
  rw [hlen3]
  refine foldL_eq (by omega) fun q hq => ?_
  have h := done q (by rw [hlo]; exact hq)
  simp only [MlFold.foldE, MlFold.loIx, MlFold.tabW, MlFold.t0Of, MlFold.t1Of, hto, hwm, h8, h9] at h
  exact h

end

end

end X86.Pilot.PSumFoldKit
