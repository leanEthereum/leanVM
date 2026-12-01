module

public import X86.Pilot.AddScalarsMem

/-!
# `ProverState::add_scalars`: the call to `add_scalar`

`callPre`: its precondition from `Tr`. `trStep`: `Tr` one scalar further. `wordsStep`: the frame's words kept.
-/

namespace X86.Pilot.AddScalars

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl rcBytes_length)

@[expose] public section

theorem xs_take_succ {m : MachineData} {i : Nat} (hi : i < nOf m) :
    (xsOf m).take (i + 1) = (xsOf m).take i ++
      [[word m.dmem (xsP m + BitVec.ofNat 64 (16 * i)), word m.dmem (xsP m + BitVec.ofNat 64 (16 * i + 8))]] := by
  have hl : i < (xsOf m).length := by simp [xsOf, elems, hi]
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  simp only [Option.toList_some]
  congr 2
  simp only [xsOf, elems, List.getElem_map, List.getElem_range, elem]
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [show 8 * (2 * i + 0) = 16 * i by omega, show 8 * (2 * i + 1) = 16 * i + 8 by omega]

theorem elems_len (d : DataMem) (p : BitVec 64) (w n : Nat) : (elems d p w n).length = n := by
  simp [elems]

section
variable [AllocModel] [XHostV]

/-- **`add_scalar`'s precondition** at the call. -/
theorem callPre {m : MachineData} (hpre : Pre m) {d1 : MachineData} {i : Nat} (hi : i < nOf m)
    (htr : Tr m d1.dmem i) (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 32 m) (hdf : d1.df = m.df) :
    AddScalar.Pre d1 := by
  have g := geo hpre
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  have hsv : AddScalar.selfOf d1 = selfOf m := hs
  have hvv : AddScalar.vOf d1 = vOf m := by unfold AddScalar.vOf vOf; rw [hsv]
  have hw := w384 hpre hsp
  have hR : (R 32 m).toNat = (rspOf m).toNat - 32 := toNat_below (by omega)
  have hn := observeAll_n hpre.n4 ((xsOf m).take i)
  have kS := keepIn hpre htr.fr (a := selfOf m) (n := 24) (hpre.sM.mono (by decide)) (hpre.sN.mono (by decide))
    (fun hc => (hpre.bS hc).mono (Nat.le_refl _) (by decide)) (.inl (Nat.le_refl _)) (by omega_only [sG])
    (by omega_only [sW])
  have hrM : Mapped m.dmem (tbl rcL) 192 := fun i hi => by
    rw [hpre.rcAt i (by rw [rcBytes_length]; exact hi)]; rfl
  have kR := keepIn hpre htr.fr hrM hpre.rcNw (fun hc => (hpre.rcB hc).symm) (by omega_only [rS])
    (by omega_only [rG]) (by omega_only [rW])
  have e1 : stack + 384 ≤ (rspOf d1).toNat := by rw [hsp, hR]; omega_only [h0]
  have hwn : NoWrap (W 416 m) (stack + 384 + 8) := by unfold NoWrap; omega_only [w0]
  have hwM : Mapped d1.dmem (W 416 m) (stack + 384 + 8) := by
    have h1 : Mapped m.dmem (W 416 m) (stack + 384 + 8) := hpre.stk.wMap.mono (by omega_only [])
    exact fun j hj => htr.ko _ (p0Out hpre hwn (fun hc => (hpre.bW hc).mono (Nat.le_refl _) (by omega_only []))
      j hj) (h1 j hj)
  have hwG : Apart (W 416 m) (stack + 384 + 8) base size := by unfold Apart; omega_only [wG, w0]
  have hstk : Stk 384 d1 := ⟨e1, by rw [hw]; exact hwM, by rw [hw]; exact hwn, by rw [hw]; exact hwG,
    hdf.trans hpre.stk.df⟩
  have hal : (rspOf d1).toNat % 16 = 8 := by rw [hsp, hR]; have := hpre.al; omega_only [this, h0]
  have hgr : word d1.dmem (AddScalar.selfOf d1) = 0 := by
    rw [hsv]
    have := hpre.ground
    rwa [← word_congr fun j hj => kS j (by omega_only [hj])] at this
  have hn5 : FsAbsorb.nOf d1 ≤ 5 := by
    show (word d1.dmem (reg d1 .rdi + BitVec.ofNat 64 224)).toNat ≤ 5
    rw [hs, htr.tr.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hn])]
    omega_only [hn]
  have hsM : Mapped d1.dmem (AddScalar.selfOf d1) 256 := by
    rw [hsv]; exact fun j hj => htr.ko _ (p0Out hpre hpre.sN hpre.bS j hj) (hpre.sM j hj)
  have hsW : Apart (AddScalar.selfOf d1) 256 (W 384 d1) (stack + 392) := by
    rw [hsv, hw]; unfold Apart; omega_only [sW]
  have hbW : AddScalar.capM d1 ≠ 0 →
      Apart (AddScalar.ptrM d1) (AddScalar.capM d1 * 16) (W 384 d1) (stack + 392) := by
    unfold AddScalar.capM AddScalar.ptrM
    rw [hvv, hw]
    intro hc
    have hwn' : NoWrap (W 416 m) (stack + 392) := by unfold NoWrap; omega_only [w0]
    exact curApart htr.old htr.vec hc hwn' (by omega_only []) fun q h1 h2 => inW hpre h1 (by omega_only [h2])
  have hbS : AddScalar.capM d1 ≠ 0 → Apart (AddScalar.ptrM d1) (AddScalar.capM d1 * 16) (AddScalar.selfOf d1) 232 := by
    unfold AddScalar.capM AddScalar.ptrM
    rw [hvv, hsv]
    intro hc
    exact curApart htr.old htr.vec hc (hpre.sN.mono (by decide)) (by decide) fun q h1 h2 =>
      inMapped hpre hpre.sM hpre.sN hpre.bS h1 (by omega_only [h2])
  have hrW : Apart (tbl rcL) 192 (W 384 d1) (stack + 392) := by rw [hw]; unfold Apart; omega_only [rW]
  refine ⟨hstk, hal, hgr, hn5, hsM, by rw [hsv]; exact hpre.sN, by rw [hsv]; exact hpre.sG, hsW,
    by rw [hvv]; exact htr.vec, hbW, hbS, fun j hj => (kR j (by rw [rcBytes_length] at hj; exact hj)).trans
      (hpre.rcAt j hj), hpre.rcNw, by rw [hsv]; exact hpre.rcS.mono (Nat.le_refl _) (by decide), hrW, ?_⟩
  · unfold AddScalar.lenM AddScalar.capM
    rw [hvv, htr.len]
    intro h
    rw [← h]
    have := hpre.fit
    have h4 : GrowAmortized.minNZ 16 = 4 := by decide
    unfold ncap
    rw [h4]
    omega_only [this, hi]

/-- **`Tr` one scalar further** from `add_scalar`'s postcondition. -/
theorem trStep {m : MachineData} (hpre : Pre m) {d1 d2 : MachineData} {i : Nat} (hi : i < nOf m)
    (htr : Tr m d1.dmem i) (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 32 m)
    (hc0 : reg d1 .rsi = word m.dmem (xsP m + BitVec.ofNat 64 (16 * i)))
    (hc1 : reg d1 .rdx = word m.dmem (xsP m + BitVec.ofNat 64 (16 * i + 8))) (hq : AddScalar.Post d1 d2) :
    Tr m d2.dmem (i + 1) := by
  have hsv : AddScalar.selfOf d1 = selfOf m := hs
  have hvv : AddScalar.vOf d1 = vOf m := by unfold AddScalar.vOf vOf; rw [hsv]
  have hn := observeAll_n hpre.n4 ((xsOf m).take i)
  have ht2 := addScalar_tAt (by rw [hsv]; exact htr.tr) hn hq
  obtain ⟨-, -, hV2, hel2, hR, hF, hS⟩ := hq
  unfold AddScalar.ptrM AddScalar.blkM at hR hS
  rw [hvv] at hV2 hel2 hR hS
  have hx1 : AddScalar.xsOf d1 = ysOf m ++ (xsOf m).take i := by
    unfold AddScalar.xsOf AddScalar.ptrM AddScalar.lenM
    rw [hvv, htr.len]
    exact htr.el
  have hlen2 : lenAt d2.dmem (vOf m) = lenM m + (i + 1) := by
    have h := congrArg List.length hel2
    rw [elems_len, List.length_append, hx1, List.length_append, List.length_take] at h
    simp only [ysOf, xsOf, elems_len, List.length_cons, List.length_nil] at h
    omega_only [h, hi]
  have hold2 : Old m d2.dmem := fun j hj => by
    by_cases hin : InRange (ptrAt d1.dmem (vOf m)) (blkAt d1.dmem (vOf m) 16)
        (ptrAt d2.dmem (vOf m) + BitVec.ofNat 64 j)
    · have := htr.old _ (Nat.lt_of_lt_of_le hin (blk_le _ _))
      rwa [inRange_eq] at this
    · have hn0 := hR.1 j hj hin
      by_cases hp : InRange (ptrM m) (blkM m) (ptrAt d2.dmem (vOf m) + BitVec.ofNat 64 j)
      · exact .inl hp
      · right
        cases hm : m.dmem.get? (ptrAt d2.dmem (vOf m) + BitVec.ofNat 64 j) with
        | none => rfl
        | some b =>
          have := htr.ko _ hp (by rw [hm]; rfl)
          rw [hn0] at this
          cases this
  have hc2 : capAt d2.dmem (vOf m) ≠ 0 := by
    have := hV2.le
    rw [hlen2] at this
    omega_only [this]
  refine ⟨?_, hV2, hlen2, ?_, hold2, fun q hq hp => ?_, ?_, fun q hp hq => hS.2.1 q (cur16 htr.old hq hp)
    (htr.ko q hp hq)⟩
  · rw [hsv] at ht2
    have e : absorb (observeAll (t0 m) ((xsOf m).take i)) (AddScalar.c0Of d1) (AddScalar.c1Of d1) 1 =
        observeAll (t0 m) ((xsOf m).take (i + 1)) := by
      show absorb _ (reg d1 .rsi) (reg d1 .rdx) 1 = _
      rw [hc0, hc1, xs_take_succ hi, observeAll_snoc]
      rfl
    rw [← e]
    exact ht2
  · rw [← hlen2, hel2, hx1, xs_take_succ hi, List.append_assoc]
    show _ ++ (_ ++ [[reg d1 .rsi, reg d1 .rdx]]) = _
    rw [hc0, hc1]
  · refine (hR.2.2 q (fun h0 he => ?_) (fun he => ?_)).trans (htr.live q hq hp)
    · refine cur16 htr.old hq hp ?_
      rw [he]
      unfold InRange
      rw [BitVec.sub_self]
      simpa using Nat.pos_of_ne_zero h0
    · refine curOut hold2 hq hp ?_
      rw [he]
      unfold InRange
      rw [BitVec.sub_self]
      simpa using Nat.pos_of_ne_zero (Nat.mul_ne_zero hc2 (by decide : (16 : Nat) ≠ 0))
  · refine (htr.fr.trans hF).mono fun q h => ?_
    rcases h with h | h
    · exact h
    · unfold AddScalar.Fr AddScalar.ptrM AddScalar.blkM at h
      rw [hvv, hsv, w384 hpre hsp] at h
      rcases h with h | h | h | h | h
      · exact .inl h
      · have := htr.old _ (Nat.lt_of_lt_of_le h (blk_le _ _))
        rw [inRange_eq] at this
        rcases this with h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr (.inr (.inr h')))
      · have := hold2 _ h
        rw [inRange_eq] at this
        rcases this with h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr (.inr (.inr h')))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl (AddScalar.inRange_le h (by omega_only [])))))

/-- **The frame's words** through `add_scalar`. -/
theorem wordsStep {m : MachineData} (hpre : Pre m) {d1 d2 : MachineData} {i : Nat} (htr : Tr m d1.dmem i)
    (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 32 m) (hold2 : Old m d2.dmem)
    (hF : SameOutside d1.dmem d2.dmem (AddScalar.Fr d1 d2.dmem)) (hw : WordsAt d1.dmem (B m) (ws m)) :
    WordsAt d2.dmem (B m) (ws m) := by
  have g := geo hpre
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  have hsv : AddScalar.selfOf d1 = selfOf m := hs
  have hvv : AddScalar.vOf d1 = vOf m := by unfold AddScalar.vOf vOf; rw [hsv]
  refine hw.keep hF fun p hp j hj h => ?_
  have ho : p.1 ≤ 24 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 24 + p.1 + j := by
    rw [add_nat (by rw [add_nat (by omega_only [hB, h0, w0, hW, ho])]; omega_only [hB, h0, w0, hW, ho, hj]),
      add_nat (by omega_only [hB, h0, w0, hW, ho]), hB]
  obtain ⟨hs1, hp1⟩ := inW hpre (q := B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)
    (by omega_only [e, hW, h0, ho, hj]) (by omega_only [e, hW, h0, w0, ho, hj])
  unfold AddScalar.Fr AddScalar.ptrM AddScalar.blkM at h
  rw [hvv, hsv, w384 hpre hsp] at h
  rcases h with h | h | h | h | h
  · rw [inRange_iff (by rw [add_nat (by omega_only [s0])]; omega_only [s0]), e, add_nat (by omega_only [s0])] at h
    omega_only [h, sW, hW, h0, w0, ho, hj]
  · exact cur16 htr.old hs1 hp1 h
  · exact curOut hold2 hs1 hp1 h
  · rw [inRange_iff (x := base) (n := size) (by omega_only [b0]), e] at h
    omega_only [h, wG, hW, h0, w0, ho, hj]
  · have wn : NoWrap (W 416 m) (stack + 384) := hpre.stk.wNw.mono (by omega_only [])
    rw [inRange_iff wn, e] at h
    omega_only [h, hW, h0, ho, hj]

end

end

end X86.Pilot.AddScalars
