module

public import X86.Pilot.RoundPolyDefs
public import X86.Pilot.AddScalarCall

/-!
# `ProverState::add_round_poly`: the transcript through a call of `add_scalar`

As `AddScalarsMem` and `AddScalarsCall`, over the scalars sent (`Tr m d ds`) and the larger stack: `trKeep`, `callPre`,
`trStep` (`ds` one scalar longer), `wordsStep`.
-/

namespace X86.Pilot.RoundPoly

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes tbl rcBytes_length)

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem word_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {o : Nat}
    (h : ∀ i < 8, ¬X (a + BitVec.ofNat 64 (o + i))) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h i hi

omit [AllocModel] [XHostV] in
theorem add_nat {a : BitVec 64} {o : Nat} (h : a.toNat + o < 2 ^ 64) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ h

/-- A byte in a range data memory at the entry and apart from the entry's block. -/
theorem inMapped {m : MachineData} (hpre : Pre m) {a q : BitVec 64} {n : Nat} (hM : Mapped m.dmem a n)
    (hN : NoWrap a n) (hp : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) a n) (h1 : a.toNat ≤ q.toNat)
    (h2 : q.toNat < a.toNat + n) : (m.dmem.get? q).isSome ∧ ¬InRange (ptrM m) (blkM m) q := by
  have e : a + BitVec.ofNat 64 (q.toNat - a.toNat) = q := by
    apply BitVec.eq_of_toNat_eq
    unfold NoWrap at hN
    rw [add_nat (by omega)]
    omega
  rw [← e]
  exact ⟨hM _ (by omega), p0Out hpre hN hp _ (by omega)⟩

/-- A stack byte. -/
theorem inW {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h1 : (W 648 m).toNat ≤ q.toNat)
    (h2 : q.toNat < (W 648 m).toNat + (stack + 656)) :
    (m.dmem.get? q).isSome ∧ ¬InRange (ptrM m) (blkM m) q :=
  inMapped hpre hpre.stk.wMap hpre.stk.wNw hpre.bW h1 h2

omit [XHostV] in
/-- **The current block apart** from a range data memory at the entry and apart from the entry's block. -/
theorem curApart {m : MachineData} {d : DataMem} (hO : Old m d) (hV : VecAt d (vOf m) 16)
    (hc : capAt d (vOf m) ≠ 0) {a : BitVec 64} {n : Nat} (hN : NoWrap a n) (hn : 0 < n)
    (h : ∀ q, a.toNat ≤ q.toNat → q.toNat < a.toNat + n → (m.dmem.get? q).isSome ∧ ¬InRange (ptrM m) (blkM m) q) :
    Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 16) a n := by
  obtain ⟨-, -, -, o4, -, -⟩ := hV.own hc
  refine (apart_of_out hN hn (by omega) fun j hj hin => ?_).symm
  unfold NoWrap at hN o4
  rw [inRange_iff hN] at hin
  obtain ⟨hs, hp⟩ := h _ hin.1 hin.2
  exact curOut hO hs hp (by rw [inRange_iff o4, add_nat (by omega)]; omega)

theorem w384 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 48 m) :
    W 384 d = W 432 m ∧ (W 432 m).toNat = (W 648 m).toNat + 216 := by
  have g := geo hpre
  have h0 := g.h0
  have hR : (R 48 m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have h4 : (W 432 m).toNat = (rspOf m).toNat - (stack + 432) := toNat_below (by omega_only [h0])
  refine ⟨BitVec.eq_of_toNat_eq ?_, by rw [h4, g.hW]; omega_only [h0]⟩
  rw [h4]
  unfold W
  rw [hsp, toNat_below (by rw [hR]; omega_only [h0]), hR]
  omega_only [h0]

/-- **`Tr` through writes to a stack range** below the return address. -/
theorem trKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {ds : List (List (BitVec 64))} (h : Tr m d ds)
    {a : BitVec 64}
    {len : Nat} (ha1 : (W 648 m).toNat ≤ a.toNat) (ha2 : a.toNat + len ≤ (rspOf m).toNat)
    (hf : SameOutside d d' (InRange a len)) (hk : Kept d d') : Tr m d' ds := by
  have g := geo hpre
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, -, -, -, -, -, -, -, -, hv, -⟩ := g
  have hRn : a.toNat + len ≤ 2 ^ 64 := by omega
  have slotOut : ∀ q : BitVec 64, (a.toNat + len ≤ q.toNat ∨ q.toNat < a.toNat) →
      ¬InRange a len q := fun q hq hin => by rw [inRange_iff hRn] at hin; omega
  have hS : ∀ o, o + 8 ≤ 256 → word d' (selfOf m + BitVec.ofNat 64 o) = word d (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_keep hf fun j hj => slotOut _ (by rw [add_nat (by omega)]; omega)
  have hlive : ∀ q, live d' q = live d q := fun q => by
    rw [live_congr fun j hj => hf _ (slotOut _ (by rw [add_nat (by omega)]; omega))]
  have hvw : ∀ o, o + 8 ≤ 24 → word d' (vOf m + BitVec.ofNat 64 o) = word d (vOf m + BitVec.ofNat 64 o) :=
    fun o ho => by
      unfold vOf
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hS _ (by omega)
  have h0' := hvw 0 (by decide)
  rw [BitVec.add_zero] at h0'
  have hp : ptrAt d' (vOf m) = ptrAt d (vOf m) := hvw 8 (by decide)
  have hc : capAt d' (vOf m) = capAt d (vOf m) := by unfold capAt; rw [h0']
  have hl : lenAt d' (vOf m) = lenAt d (vOf m) := by unfold lenAt; rw [hvw 16 (by decide)]
  refine ⟨⟨fun j hj => ?_, ?_⟩, h.vec.keep h0' hp hl hlive hk, hl.trans h.len, ?_, ?_,
    fun q a b => (hlive q).trans (h.live q a b), ?_, h.ko.trans hk⟩
  · rw [hS _ (by omega)]; exact h.tr.1 j hj
  · rw [hS _ (by decide)]; exact h.tr.2
  · rw [hp, ← h.el]
    refine elems_keep hf fun j hj hin => ?_
    rw [inRange_iff hRn] at hin
    obtain ⟨hs, hp0⟩ := inW hpre (q := ptrAt d (vOf m) + BitVec.ofNat 64 j) (by omega) (by omega)
    have hle := h.vec.le
    rw [h.len] at hle
    have hc0 : capAt d (vOf m) ≠ 0 := by intro h'; rw [h'] at hle; omega
    obtain ⟨-, -, -, o4, -, -⟩ := h.vec.own hc0
    unfold NoWrap at o4
    refine curOut h.old hs hp0 ?_
    rw [inRange_iff o4, add_nat (by omega)]
    omega
  · intro j hj
    rw [hp]
    rw [hc] at hj
    exact h.old j hj
  · refine (h.fr.trans hf).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact hq
    · right; right; right; left
      rw [inRange_iff hRn] at hq
      have wn : NoWrap (W 648 m) (stack + 648) := hpre.stk.wNw.mono (Nat.le_add_right _ _)
      rw [inRange_iff wn]
      omega

/-- `self`'s first 24 bytes, the round constants and `xs` keep through `Tr`. -/
theorem keepIn {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Fr m)) {a : BitVec 64}
    {n : Nat} (hM : Mapped m.dmem a n) (hN : NoWrap a n) (hp : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) a n)
    (hS : a.toNat + n ≤ (selfOf m).toNat + 24 ∨ (selfOf m).toNat + 256 ≤ a.toNat)
    (hG : a.toNat + n ≤ base.toNat ∨ base.toNat + size ≤ a.toNat)
    (hW : a.toNat + n ≤ (W 648 m).toNat ∨ (W 648 m).toNat + (stack + 656) ≤ a.toNat) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := by
  have g := geo hpre
  have w0 := g.w0
  have b0 := g.b0
  have s0 := g.s0
  unfold NoWrap at hN
  refine keepR hfr hM fun i hi => ⟨fun h => ?_, p0Out hpre hN hp i hi, fun h => ?_, fun h => ?_⟩
  · rw [inRange_iff (by rw [add_nat (by omega)]; omega), add_nat (by omega), add_nat (by omega)] at h
    omega
  · rw [inRange_iff (x := base) (n := size) (by omega), add_nat (by omega)] at h
    omega
  · have wn : NoWrap (W 648 m) (stack + 648) := hpre.stk.wNw.mono (Nat.le_add_right _ _)
    rw [inRange_iff wn, add_nat (by omega)] at h
    omega

end

theorem elems_len (d : DataMem) (p : BitVec 64) (w n : Nat) : (elems d p w n).length = n := by
  simp [elems]

section
variable [AllocModel] [XHostV]

/-- **`add_scalar`'s precondition** at the call. -/
theorem callPre {m : MachineData} (hpre : Pre m) {d1 : MachineData} {ds : List (List (BitVec 64))}
    (hl : ds.length < nOf m) (htr : Tr m d1.dmem ds) (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 48 m)
    (hdf : d1.df = m.df) :
    AddScalar.Pre d1 := by
  have g := geo hpre
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  have hsv : AddScalar.selfOf d1 = selfOf m := hs
  have hvv : AddScalar.vOf d1 = vOf m := by unfold AddScalar.vOf vOf; rw [hsv]
  obtain ⟨hw, h432⟩ := w384 hpre hsp
  have hR : (R 48 m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have hn := observeAll_n hpre.n4 ds
  have kS := keepIn hpre htr.fr (a := selfOf m) (n := 24) (hpre.sM.mono (by decide)) (hpre.sN.mono (by decide))
    (fun hc => (hpre.bS hc).mono (Nat.le_refl _) (by decide)) (.inl (Nat.le_refl _)) (by omega_only [sG])
    (by omega_only [sW])
  have hrM : Mapped m.dmem (tbl rcL) 192 := fun i hi => by
    rw [hpre.rcAt i (by rw [rcBytes_length]; exact hi)]; rfl
  have kR := keepIn hpre htr.fr hrM hpre.rcNw (fun hc => (hpre.rcB hc).symm) (by omega_only [rS])
    (by omega_only [rG]) (by omega_only [rW])
  have e1 : stack + 384 ≤ (rspOf d1).toNat := by rw [hsp, hR]; omega_only [h0]
  have hwn : NoWrap (W 432 m) (stack + 384 + 8) := by unfold NoWrap; omega_only [w0, h432]
  have hwM : Mapped d1.dmem (W 432 m) (stack + 384 + 8) := by
    have h1 : Mapped m.dmem (W 432 m) (stack + 384 + 8) := (part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _)
      (b := W 432 m) (n := stack + 384 + 8) (by omega_only [h432]) (by omega_only [h432])).1
    exact fun j hj => htr.ko _ (p0Out hpre hwn (fun hc => by
      have := hpre.bW hc; unfold Apart at this ⊢; omega_only [this, h432]) j hj) (h1 j hj)
  have hwG : Apart (W 432 m) (stack + 384 + 8) base size := by unfold Apart; omega_only [wG, w0, h432]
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
    rw [hsv, hw]; unfold Apart; omega_only [sW, h432, w0]
  have hbW : AddScalar.capM d1 ≠ 0 →
      Apart (AddScalar.ptrM d1) (AddScalar.capM d1 * 16) (W 384 d1) (stack + 392) := by
    unfold AddScalar.capM AddScalar.ptrM
    rw [hvv, hw]
    intro hc
    have hwn' : NoWrap (W 432 m) (stack + 392) := by unfold NoWrap; omega_only [w0, h432]
    exact curApart htr.old htr.vec hc hwn' (by omega_only []) fun q h1 h2 =>
      inW hpre (by omega_only [h1, h432]) (by omega_only [h2, h432])
  have hbS : AddScalar.capM d1 ≠ 0 → Apart (AddScalar.ptrM d1) (AddScalar.capM d1 * 16) (AddScalar.selfOf d1) 232 := by
    unfold AddScalar.capM AddScalar.ptrM
    rw [hvv, hsv]
    intro hc
    exact curApart htr.old htr.vec hc (hpre.sN.mono (by decide)) (by decide) fun q h1 h2 =>
      inMapped hpre hpre.sM hpre.sN hpre.bS h1 (by omega_only [h2])
  have hrW : Apart (tbl rcL) 192 (W 384 d1) (stack + 392) := by rw [hw]; unfold Apart; omega_only [rW, h432, w0]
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
    omega_only [this, hl]

/-- **`Tr` one scalar further** from `add_scalar`'s postcondition. -/
theorem trStep {m : MachineData} (hpre : Pre m) {d1 d2 : MachineData} {ds : List (List (BitVec 64))}
    (htr : Tr m d1.dmem ds) (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 48 m) (hq : AddScalar.Post d1 d2) :
    Tr m d2.dmem (ds ++ [[reg d1 .rsi, reg d1 .rdx]]) := by
  have hsv : AddScalar.selfOf d1 = selfOf m := hs
  have hvv : AddScalar.vOf d1 = vOf m := by unfold AddScalar.vOf vOf; rw [hsv]
  have hn := observeAll_n hpre.n4 ds
  have ht2 := addScalar_tAt (by rw [hsv]; exact htr.tr) hn hq
  obtain ⟨-, -, hV2, hel2, hR, hF, hS⟩ := hq
  unfold AddScalar.ptrM AddScalar.blkM at hR hS
  rw [hvv] at hV2 hel2 hR hS
  have hx1 : AddScalar.xsOf d1 = ysOf m ++ ds := by
    unfold AddScalar.xsOf AddScalar.ptrM AddScalar.lenM
    rw [hvv, htr.len]
    exact htr.el
  have hlen2 : lenAt d2.dmem (vOf m) = lenM m + (ds ++ [[reg d1 .rsi, reg d1 .rdx]]).length := by
    have h := congrArg List.length hel2
    rw [elems_len, List.length_append, hx1, List.length_append] at h
    simp only [ysOf, elems_len, List.length_cons, List.length_nil, List.length_append] at h ⊢
    omega_only [h]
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
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega_only [this]
  refine ⟨?_, hV2, hlen2, ?_, hold2, fun q hq hp => ?_, ?_, fun q hp hq => hS.2.1 q (cur16 htr.old hq hp)
    (htr.ko q hp hq)⟩
  · rw [hsv] at ht2
    rw [observeAll_snoc]
    exact ht2
  · rw [← hlen2, hel2, hx1, List.append_assoc]
    rfl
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
      rw [hvv, hsv, (w384 hpre hsp).1] at h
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
      · obtain ⟨-, h432⟩ := w384 hpre hsp
        have w0 := (geo hpre).w0
        have wn1 : NoWrap (W 432 m) (stack + 384) := by unfold NoWrap; omega_only [h432, w0]
        have wn2 : NoWrap (W 648 m) (stack + 648) := hpre.stk.wNw.mono (by omega_only [])
        rw [inRange_iff wn1] at h
        refine .inr (.inr (.inr (.inl ?_)))
        rw [inRange_iff wn2]
        omega_only [h, h432]

/-- **The frame's words** through `add_scalar`. -/
theorem wordsStep {m : MachineData} (hpre : Pre m) {d1 d2 : MachineData} {ds : List (List (BitVec 64))}
    (htr : Tr m d1.dmem ds)
    (hs : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = R 48 m) (hold2 : Old m d2.dmem)
    (hF : SameOutside d1.dmem d2.dmem (AddScalar.Fr d1 d2.dmem)) (hw : WordsAt d1.dmem (B m) (ws m)) :
    WordsAt d2.dmem (B m) (ws m) := by
  have g := geo hpre
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  have hsv : AddScalar.selfOf d1 = selfOf m := hs
  have hvv : AddScalar.vOf d1 = vOf m := by unfold AddScalar.vOf vOf; rw [hsv]
  refine hw.keep hF fun p hp j hj h => ?_
  have ho : p.1 ≤ 40 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 40 + p.1 + j := by
    rw [add_nat (by rw [add_nat (by omega_only [hB, h0, w0, hW, ho])]; omega_only [hB, h0, w0, hW, ho, hj]),
      add_nat (by omega_only [hB, h0, w0, hW, ho]), hB]
  obtain ⟨hs1, hp1⟩ := inW hpre (q := B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)
    (by omega_only [e, hW, h0, ho, hj]) (by omega_only [e, hW, h0, w0, ho, hj])
  obtain ⟨hw, h432⟩ := w384 hpre hsp
  unfold AddScalar.Fr AddScalar.ptrM AddScalar.blkM at h
  rw [hvv, hsv, hw] at h
  rcases h with h | h | h | h | h
  · rw [inRange_iff (by rw [add_nat (by omega_only [s0])]; omega_only [s0]), e, add_nat (by omega_only [s0])] at h
    omega_only [h, sW, hW, h0, w0, ho, hj]
  · exact cur16 htr.old hs1 hp1 h
  · exact curOut hold2 hs1 hp1 h
  · rw [inRange_iff (x := base) (n := size) (by omega_only [b0]), e] at h
    omega_only [h, wG, hW, h0, w0, ho, hj]
  · have wn : NoWrap (W 432 m) (stack + 384) := by unfold NoWrap; omega_only [h432, w0]
    rw [inRange_iff wn, e] at h
    omega_only [h, hW, h0, ho, hj, h432]

end

end

end X86.Pilot.RoundPoly
