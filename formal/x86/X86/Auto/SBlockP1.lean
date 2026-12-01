module

public import X86.Auto.SBlockInv

/-!
# `Sequences::block`, the `StackXf` path: the loop

The head (`I3`): `i` = ghost 22 words of `out` written (`OutAt`). Back from `x_at` (`I4`): the word in ghost 32. The
carve (`I5`): element `i` of `out` at ghost 40.
-/

namespace X86.Auto.SBlock

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Block_6b0bc3d6
open X86.Pilot.XmulXAt (T)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The first `i` words of `out` are the model's. -/
def OutAt (d : DataMem) (m : MachineData) (i : Nat) : Prop :=
  ∀ i' < i, word d (outP m + BitVec.ofNat 64 (8 * i')) = outV m i'

abbrev iN (g : Nat → BitVec 64) : Nat := (g 22).toNat

def I3 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d.dmem ∧ g 30 = rp m ∧ g 31 = BitVec.ofNat 64 (rl m) ∧ iN g < 64 ∧ OutAt d.dmem m (iN g)
def I4 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I3 m g d ∧ g 32 = outV m (iN g)
def I5 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I4 m g d ∧ g 40 = outP m + BitVec.ofNat 64 (8 * iN g)

omit [AllocModel] in
/-- **From the row to the head**: no word written yet. -/
theorem step2 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c2 (I2 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c3 (I3 m) g' st') st := by
  obtain ⟨hK, hW, h30, h31⟩ := id hA.p
  refine hA.walk hp w2 (by walk_ret) ?_
  auto_leaves cut (
    auto_toH hA c3 (I3 m) [I3, Keep, iN, OutAt] with ((22, .lit 0) :: Skel.idσ [18, 30, 31]) pre (
      have hW' : Wr m st'.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel)))
    · exact fun q hq => nomatch hq)

/-- The row, nonempty, is inside the words. -/
theorem rowW (hpre : PreV m) (ht : tagN m ≤ 1) (h : 0 < rl m) : Wi (rp m, 8 * rl m) (wP m, 8 * wN m) := by
  have hr := hpre.row
  have hn : NoWrap (wP m) (8 * wN m) := hpre.sep.nw (wP m, 8 * wN m) (by simp [ro, shape, ht])
  unfold NoWrap at hn
  have hnb : rowBad m = false := by
    cases hb : rowBad m
    · rfl
    · unfold rl at h; simp [hb] at h
  have e3 : rowLen m = wN m := by unfold rowLen; simp [ht]
  have e4 : rowBase m = wP m := by unfold rowBase; simp [ht]
  have e5 : esz m = 8 := by unfold esz; simp [ht]
  have hl : rl m = rowN m := by unfold rl; simp [hnb]
  have hrp : rp m = wP m + BitVec.ofNat 64 (8 * (rowL m * rowN m)) := by
    unfold rp; simp [hnb, e4, e5]
  have hge : (rowL m + 1) * rowN m ≤ rowLen m := by
    unfold rowBad at hnb; simpa using hnb
  have hsucc : (rowL m + 1) * rowN m = rowL m * rowN m + rowN m := by rw [Nat.add_mul, Nat.one_mul]
  rw [e3] at hge
  show (wP m).toNat ≤ (rp m).toNat ∧ (rp m).toNat + 8 * rl m ≤ (wP m).toNat + 8 * wN m
  rw [hrp, toNat_add_ofNat _ _ (by omega), hl]
  omega

/-- `x_at::<F64>`'s precondition at a call (RSP at `W m + o`) from the views. -/
theorem xPre (hpre : PreV1 m) {d : MachineData} (hk : Kept m.dmem d.dmem) {o : Nat} (ho : o + 8 ≤ 208)
    (hsp : rspOf d = W m + BitVec.ofNat 64 o) (hsl : XmulXAt.slOf d = rp m) (hle : XmulXAt.lenOf d = rl m) :
    XmulXAt.Pre d := by
  have ht := hpre.t1
  have hS := hpre.v.sep.kept hk
  have hw : (own m ++ ro m)[3]? = some (wP m, 8 * wN m) := by simp [own, ro, shape, ht]
  have hT : (own m ++ ro m)[4]? = some (T, 1536) := by simp [own, ro, shape, ht]
  have hfr : Wi (rspOf d, 8) (W m, 208) := by
    rw [hsp]; exact wi_off (nwW hpre.v) ho (by decide)
  have hwf : (own m)[0]? = some (W m, 208) := rfl
  have apT : Apart (T, 1536).1 (T, 1536).2 (rspOf d) 8 := by
    refine Or.symm ((ap_wi hfr (wi_refl _) (hS.ap_idx hwf hT (by decide))).apart (by show 0 < 8; omega)
      (by show 0 < 1536; omega))
  have hrow : 0 < rl m → Wi (rp m, 8 * rl m) (wP m, 8 * wN m) :=
    fun h => rowW hpre.v (by omega) h
  have hro : Ap (W m, 208) (wP m, 8 * wN m) :=
    hS.ro (W m, 208) (by simp [own]) (wP m, 8 * wN m) (by simp [ro, shape, ht])
  refine ⟨?_, ?_, (hS.wIn (j := 4) ⟨_, hT, wi_refl _⟩).1, (hS.wIn (j := 4) ⟨_, hT, wi_refl _⟩).2.1,
    by rw [hsp]; exact mapP hpre.v hk ho, by rw [hsp]; exact nwP (nwW hpre.v) ho (by decide), ?_, ?_, apT⟩
  · rw [hsl, hle]
    by_cases h0 : rl m = 0
    · rw [h0]; exact fun i hi => absurd hi (by omega)
    · exact (hS.wIn (j := 3) ⟨_, hw, hrow (by omega)⟩).1
  · rw [hsl, hle]
    by_cases h0 : rl m = 0
    · rw [h0]; show (rp m).toNat + 8 * 0 ≤ 2 ^ 64; have := (rp m).isLt; omega
    · exact (hS.wIn (j := 3) ⟨_, hw, hrow (by omega)⟩).2.1
  · intro hpos
    rw [hsl, hle]
    rw [hle] at hpos
    have hwi := hrow hpos
    have hwN : 0 < wN m := by
      have h0 : (wP m).toNat ≤ (rp m).toNat := hwi.1
      have h1 : (rp m).toNat + 8 * rl m ≤ (wP m).toNat + 8 * wN m := hwi.2
      omega
    exact apart_wi hwi (hpre.v.rowT (by omega) hwN)
  · intro hpos
    rw [hsl, hle]
    rw [hle] at hpos
    exact Or.symm ((ap_wi hfr (hrow hpos) hro).apart (by show 0 < 8; omega) (by
      show 0 < 8 * rl m; omega))

omit [XHostV] [AllocModel] in
theorem hAt_congr {d d' : DataMem} {P : BitVec 64} {len : Nat}
    (h : ∀ i < len, word d' (P + BitVec.ofNat 64 (8 * i)) = word d (P + BitVec.ofNat 64 (8 * i))) (i : Nat) :
    XmulXAt.hAt d' P len i = XmulXAt.hAt d P len i := by
  unfold XmulXAt.hAt
  by_cases hi : i < len
  · simp only [hi, ↓reduceIte]; exact h i hi
  · simp only [hi, ↓reduceIte]

omit [AllocModel] in
theorem xAt_congr {d d' : DataMem} {P c : BitVec 64} {len : Nat}
    (h : ∀ i < len, word d' (P + BitVec.ofNat 64 (8 * i)) = word d (P + BitVec.ofNat 64 (8 * i)))
    (h2 : ∀ t < 64, word d' (T + BitVec.ofNat 64 (1024 + 8 * t)) = word d (T + BitVec.ofNat 64 (1024 + 8 * t))) :
    XmulXAt.xAt d' P len T c = XmulXAt.xAt d P len T c := by
  unfold XmulXAt.xAt
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, hAt_congr h, h2 _ (XmulXAt.ctz_lt hc)]

omit [AllocModel] in
theorem OutAt.keep {d d' : DataMem} {m : MachineData} {i : Nat} (hs : SameOn d d' (outP m, 512))
    (hn : NoWrap (outP m) 512) (hi : i ≤ 64) (h : OutAt d m i) : OutAt d' m i := fun i' hi' => by
  rw [SameOn.word hs hn (o := 8 * i') (by omega)]
  exact h i' hi'

theorem rl_lt (hpre : PreV1 m) : rl m < 2 ^ 64 := by
  have ht := hpre.t1
  have e2 : rowN m = (sw m 1).toNat := by unfold rowN; simp [ht]
  have := (sw m 1).isLt
  unfold rl
  cases hb : rowBad m
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

/-- A read-only cell, kept. -/
theorem keepRo (hpre : PreV1 m) {d : DataMem} (hw : Wr m d) {j : Nat} {c : Rng} (hc : (own m ++ ro m)[j]? = some c)
    (hj : j ∉ [0, 2]) : SameOn m.dmem d c :=
  hpre.v.sep.keepOut (I := [0, 2]) (F := [(W m, 200), (outP m, 512)])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) hw j c hc hj

/-- **The call of `x_at`**: the word `i` as the callee computes it. -/
theorem step3 (hp : Placed code k) (hpre : PreV1 m)
    (hx : Spec (Labels.label X86.Code.F.Xmul_x_at_940e32ff.sym) XmulXAt.Pre XmulXAt.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c3 (I3 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c4 (fun g' d => I4 m g' d ∧ iN g' = iN g) g' st') st := by
  obtain ⟨hK, hW, h30, h31, hlt, hOut⟩ := id hA.p
  have ht := hpre.t1
  have hrl := rl_lt hpre
  have hl31 : (g 31).toNat = rl m := by rw [h31, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrl
  refine hA.walk hp w3 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hx ok34 (fun g' d => I4 m g' d ∧ iN g' = iN g)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rsp] with (W m)
      have hsp' : rspOf st1.data = W m + BitVec.ofNat 64 120 := hsp
    · exact xPre hpre hk (o := 120) (by omega) hsp' (hdi.trans h30)
        (by show (st1.data.regs.get64 .rsi).toNat = _; rw [hsi, hl31])
    · exact ⟨SameOutside.of_eq hq.2.1 _, hq.2.2⟩
    · have hW1 : Wr m st1.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel))
      have hS := hpre.v.sep
      have hfr : SameOutside st.data.dmem st1.data.dmem fun a => ∃ c ∈ [(fb m 200, 200)], In c a :=
        At2H.leafFr hA rfl hm (by decide +kernel)
      have hapo : Ap (W m, 208) (outP m, 512) := hS.ap_own (i := 0) (j := 2) rfl rfl (by decide)
      have hOut1 : SameOn st.data.dmem st1.data.dmem (outP m, 512) :=
        sameOn_ap hfr (fun c hc => by
          rw [List.mem_singleton.mp hc]
          exact ⟨ap_wi (⟨Nat.le_refl _, by dsimp only; omega⟩ : Wi (W m, 200) (W m, 208)) (wi_refl _) hapo,
            (nwW hpre.v).mono (by omega)⟩) (hS.nw (outP m, 512) (by simp [own]))
      have hw3 := keepRo hpre hW1 (j := 3) (c := (wP m, 8 * wN m)) (by simp [own, ro, shape, ht]) (by decide)
      have hT4 := keepRo hpre hW1 (j := 4) (c := (T, 1536)) (by simp [own, ro, shape, ht]) (by decide)
      have hcc : XmulXAt.cOf st1.data = BitVec.ofNat 64 (atN m + iN g) := by
        show st1.data.regs.get64 .rdx = _
        have e22 : BitVec.ofNat 64 (iN g) = g 22 := by unfold iN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [hdx, hK, ← e22, ← BitVec.ofNat_add]
      have hq1 := hq.1
      rw [hcc] at hq1
      have hsl : XmulXAt.slOf st1.data = rp m := hdi.trans h30
      have hle : XmulXAt.lenOf st1.data = rl m := by
        show (st1.data.regs.get64 .rsi).toNat = _; rw [hsi, hl31]
      rw [hsl, hle] at hq1
      have hslice : SameOn m.dmem st1.data.dmem (rp m, 8 * rl m) := by
        by_cases h0 : rl m = 0
        · rw [h0]; intro a ha; exact absurd ha (by show ¬ (a - rp m).toNat < 8 * 0; omega)
        · exact SameOn.sub hw3 (rowW hpre.v (by omega) (by omega))
            (hS.nw (wP m, 8 * wN m) (by simp [own, ro, shape, ht]))
      have hnwr : NoWrap (rp m) (8 * rl m) := by
        by_cases h0 : rl m = 0
        · rw [h0]; show (rp m).toNat + 8 * 0 ≤ 2 ^ 64; have := (rp m).isLt; omega
        · exact nowrap_within (rowW hpre.v (by omega) (by omega))
            (hS.nw (wP m, 8 * wN m) (by simp [own, ro, shape, ht]))
      have hcong : XmulXAt.xAt st1.data.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + iN g)) =
          XmulXAt.xAt m.dmem (rp m) (rl m) T (BitVec.ofNat 64 (atN m + iN g)) :=
        xAt_congr (fun i hi => by
          have := SameOn.word hslice hnwr (o := 8 * i) (by omega)
          exact this) (fun t ht => by
          have := SameOn.word hT4 (hS.nw (T, 1536) (by simp [own, ro, shape])) (o := 1024 + 8 * t) (by omega)
          exact this)
      have hout : st2.data.regs.get64 .rax = outV m (iN g) := by
        rw [hq1, hcong]
        unfold outV
        simp [ht]
      unfold I4 I3 Keep iN
      auto_ghosts
      refine ⟨⟨⟨hK, ?_, h30, h31, hlt, ?_⟩, hout⟩, True.intro⟩
      · rw [hq.2.1]; exact hW1
      · rw [hq.2.1]
        exact OutAt.keep hOut1 (hS.nw (outP m, 512) (by simp [own])) (by unfold iN at hlt; omega) hOut)

/-- Element `i` of `out` carved. -/
theorem stepC4 (hpre : PreV1 m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c4 (I4 m) g st) :
    At2H k m 200 [] c5 (I5 m) (carveG c4 c5 40 oX (c4.envAt k g st.data)) st := by
  obtain ⟨⟨hK, hW, h30, h31, hlt, hOut⟩, h32⟩ := id hA.p
  have hy : (c4.H k g st.data)[0]? = some (g 8, 512) := rfl
  have hg8 : g 8 = outP m := Fixed.r8 hA.fixed
  have hno : NoWrap (outP m) 512 := hpre.v.sep.nw (outP m, 512) (by simp [own])
  have e22 : BitVec.ofNat 64 (iN g) = g 22 := by unfold iN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e8 : g 22 * 8#64 = BitVec.ofNat 64 (8 * iN g) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, ← e22, BitVec.toNat_ofNat]
    show (iN g % 2 ^ 64 * 8) % 2 ^ 64 = (8 * iN g) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : iN g < 2 ^ 64), Nat.mul_comm]
  refine At2H.carveH hA 40 8 0 oX ok45 hy ?_ ?_
  · unfold Within
    auto_ghosts
    rw [hg8, e8]
    unfold NoWrap at hno
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · unfold I5 I4 I3 Keep iN
    auto_ghosts
    refine ⟨⟨⟨hK, hW, h30, h31, hlt, hOut⟩, h32⟩, ?_⟩
    rw [hg8, e8]

omit [XHostV] [AllocModel] in
theorem nwP512 {b : BitVec 64} {o l : Nat} (hnw : NoWrap b 512) (h : o + l ≤ 512) (hl : 0 < l) :
    NoWrap (b + BitVec.ofNat 64 o) l := by
  unfold NoWrap at hnw ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] [AllocModel] in
theorem apOut {b : BitVec 64} {i i' : Nat} (hnw : NoWrap b 512) (h : i' < i) (hi : i < 64) :
    Apart (b + BitVec.ofNat 64 (8 * i')) 8 (b + BitVec.ofNat 64 (8 * i)) 8 := by
  unfold NoWrap at hnw
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A store of word `i` of `out` keeps the earlier words and the writes `Wr`. -/
theorem outStore (hpre : PreV m) {d d' : DataMem} {i : Nat} (hi : i < 64) (hw : Wr m d) (ho : OutAt d m i)
    (hs : SameOutside d d' fun a => ∃ c ∈ [(W m, 200), (outP m + BitVec.ofNat 64 (8 * i), 8)], In c a)
    (hv : word d' (outP m + BitVec.ofNat 64 (8 * i)) = outV m i) : Wr m d' ∧ OutAt d' m (i + 1) := by
  have hS := hpre.sep
  have hno : NoWrap (outP m) 512 := hS.nw (outP m, 512) (by simp [own])
  have hapo : Ap (W m, 208) (outP m, 512) := hS.ap_own (i := 0) (j := 2) rfl rfl (by decide)
  refine ⟨SameOutside.cells (F := [(W m, 200), (outP m, 512)]) hw hs fun c hc => ?_, fun i' hi' => ?_⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨(W m, 200), by simp, wi_refl _, (nwW hpre).mono (by omega)⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨(outP m, 512), by simp, wi_off hno (by omega) (by decide), hno⟩
  · by_cases hii : i' = i
    · subst hii; exact hv
    · have hlt : i' < i := by omega
      have hk : SameOn d d' (outP m + BitVec.ofNat 64 (8 * i'), 8) := sameOn_ap hs (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨ap_wi (⟨Nat.le_refl _, by dsimp only; omega⟩ : Wi (W m, 200) (W m, 208))
              (wi_off hno (by omega) (by decide)) hapo, (nwW hpre).mono (by omega)⟩
          · rw [List.mem_singleton.mp hc]
            exact ⟨Or.inr (Or.inr (Or.symm (apOut hno hlt hi))), nwP512 hno (by omega) (by show 0 < 8; omega)⟩)
        (nwP512 hno (by omega) (by show 0 < 8; omega))
      have := SameOn.word hk (nwP512 hno (by omega) (by show 0 < 8; omega)) (o := 0) (by show 0 + 8 ≤ 8; omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [this]
      exact ho i' hlt

/-- **The store of word `i`**: the next word, or the return. -/
theorem step5 (hp : Placed code k) (hpre : PreV1 m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 200 [] c5 (I5 m) g st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ g', At2H k m 200 [] c3 (I3 m) g' st' ∧ iN g' = iN g + 1) st := by
  obtain ⟨⟨⟨hK, hW, h30, h31, hlt, hOut⟩, h32⟩, h40⟩ := id hA.p
  have hS := hpre.v.sep
  have hno : NoWrap (outP m) 512 := hS.nw (outP m, 512) (by simp [own])
  have hapo : Ap (W m, 208) (outP m, 512) := hS.ap_own (i := 0) (j := 2) rfl rfl (by decide)
  have e22 : BitVec.ofNat 64 (iN g) = g 22 := by unfold iN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt64 : iN g < 64 := hlt
  have hnwo : NoWrap (outP m) 512 := hno
  have e1 : (g 22 + 1#64).toNat = iN g + 1 := by
    rw [BitVec.toNat_add]
    show ((g 22).toNat + 1) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by have h : (g 22).toNat < 64 := hlt64; omega)
  have e8 : (g 22 * 8#64 + 8#64).toNat = 8 * iN g + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, ← e22, BitVec.toNat_ofNat]
    show (((iN g % 2 ^ 64) * 8) % 2 ^ 64 + 8) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : iN g < 2 ^ 64), Nat.mod_eq_of_lt (by omega : iN g * 8 < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hs : ∀ {st' : MachineState} {S : SState}, Match (c5.envAt k g st.data) S st'.data →
      wrOkR 200 [(2, 0, 8)] S = true → SameOutside st.data.dmem st'.data.dmem
        fun a => ∃ c ∈ [(W m, 200), (outP m + BitVec.ofNat 64 (8 * iN g), 8)], In c a := fun hm hok =>
    (At2H.leafCells hA rfl hm hok).mono fun a ⟨c, hc, hin⟩ => ⟨c, by
      have hcells : cellsOf c5 g [(2, 0, 8)] = [(g 40 + BitVec.ofNat 64 0, 8 - 0)] := rfl
      rw [hcells] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · rw [List.mem_singleton.mp hc]
        simp [h40], hin⟩
  refine hA.walk hp w5 (by walk_ret) ?_
  auto_leaves ret (
    auto_retW hA [2]
    conds hc []
    have hwo := hs hm (by decide +kernel)
    have hv : word st'.data.dmem (outP m + BitVec.ofNat 64 (8 * iN g)) = outV m (iN g) := by
      have := At2H.leafWord hA hm (r := 2) rfl (o := 0) (by decide) (t := .var 32) (by decide +kernel)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h40] at this
      exact this.trans h32
    have hst := outStore hpre.v hlt64 hW hOut hwo hv
    have hi63 : iN g + 1 = 64 := by
      have h22 : (g 22).toNat < 64 := hlt64
      show (g 22).toNat + 1 = 64
      omega
    refine .inl ⟨h1, h2, ⟨⟨hst.1, h3⟩, fun i hi => hst.2 i (by omega)⟩⟩) cut (
    auto_toH hA c3 (I3 m) [I3, Keep, iN, OutAt, e1] with (Skel.idσ [18, 30, 31]) pre (
      have hwo := hs hm (by decide +kernel)
      have hv : word st'.data.dmem (outP m + BitVec.ofNat 64 (8 * iN g)) = outV m (iN g) := by
        have := At2H.leafWord hA hm (r := 2) rfl (o := 0) (by decide) (t := .var 32) (by decide +kernel)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h40] at this
        exact this.trans h32
      have hst := outStore hpre.v hlt64 hW hOut hwo hv
      have hW' : Wr m st'.data.dmem := hst.1
      have hO' : OutAt st'.data.dmem m ((g 22 + 1#64).toNat) := by rw [e1]; exact hst.2
      have hO'' : OutAt st'.data.dmem m ((g 22).toNat + 1) := hst.2
      conds hc [])
    · intro q hq
      rw [show c3.hregs = [] from rfl] at hq
      cases hq)

/-- **`Sequences::block` on a `StackXf`**: the contract. -/
theorem spec1 (hp : Placed code k)
    (hrow : Spec (Labels.label X86.Code.F.Whir_lanes_row_47b037e3.sym) WhirRow8.Pre WhirRow8.Post)
    (hx : Spec (Labels.label X86.Code.F.Xmul_x_at_940e32ff.sym) XmulXAt.Pre XmulXAt.Post) :
    Spec (Host.addrOf k) PreV1 PostV := fun m hpre =>
  (step0 hp hpre hrow).bind fun _ ⟨g, hA⟩ =>
    (step2 hp hA).bind fun _ ⟨g3, hA3⟩ =>
      Sym.loop (Q := Ret m) (fun n st => ∃ g, n = 64 - iN g ∧ At2H k m 200 [] c3 (I3 m) g st)
        (fun _ _ ⟨g, hn, hA⟩ => (step3 hp hpre hx hA).bind fun st4 ⟨g4, h4⟩ =>
          (step5 hp hpre (stepC4 hpre { h4 with p := h4.p.1 })).mono fun _ q => q.elim .inl fun ⟨g', hB, e⟩ =>
            .inr ⟨_, by
              have h1 := hA.p.2.2.2.2.1
              have h2 := hB.p.2.2.2.2.1
              have e1 := h4.p.2
              have e2 : iN (carveG c4 c5 40 oX (c4.envAt k g4 st4.data)) = iN g4 := rfl
              omega, g', rfl, hB⟩)
        ⟨g3, rfl, hA3⟩

end

end

end X86.Auto.SBlock
