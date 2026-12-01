module

public import X86.Pilot.LayoutBuildTailIface
public import X86.Pilot.LayoutBuildMidAlloc
public import X86.Pilot.LayoutBuildSplitEnv

/-!
# `cpu::layout::build`: what the tail's steps share

A buffer's words through a step whose writes miss it (`bufKeep`); `TK` through a step writing the frame's top only
(`TK.step`), through a nonnull `__rust_alloc` (`TK.alloc`), with an empty buffer added (`TK.add0`); the frame's
offsets of `LV` (`lv_off`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

/-- A byte of a buffer at a word's offset. -/
theorem inBuf {b : BitVec 64} {nb i j : Nat} (hnw : NoWrap b nb) (hi : 8 * i + 8 ≤ nb) (hj : j < 8) :
    InRange b nb (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
  unfold NoWrap at hnw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold InRange
  rw [BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

theorem lv_off {m : MachineData} {G Q Wp P : BitVec 64} {cap : Nat} :
    ∀ p ∈ LV m G Q Wp P cap, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [LV, L14w, LOw, LSw, LPw, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl) <;> simp

section
variable [AllocModel]

omit [AllocModel] in
/-- **A buffer's words** through a step whose writes miss it. -/
theorem bufKeep {d d' : DataMem} {b : BitVec 64} {nb : Nat} (hnw : NoWrap b nb) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ a, X a → InRange b nb a → False) :
    ∀ i, 8 * i + 8 ≤ nb → word d' (b + BitVec.ofNat 64 (8 * i)) = word d (b + BitVec.ofNat 64 (8 * i)) :=
  fun _ hi => hf.word fun _ hj hx => hX _ hx (inBuf hnw hi hj)

variable [XHostV]

/-- The windows' and `virt`'s buffers, nonempty, owned. -/
theorem tkBufs {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp P : BitVec 64}
    {cap : Nat} {L : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d : MachineData}
    (hT : TK D m G Q Wp P cap L bs d) :
    Own m d.dmem Wp (16 * ncol m) ∧ 16 * ncol m ≠ 0 ∧ Own m d.dmem P (8 * cap) ∧ 8 * cap ≠ 0 := by
  have nc := h.ck.nc
  have hc := hT.capB
  refine ⟨hT.kk.own (Wp, 16 * ncol m) (by simp [bs3]), by rw [nc]; decide, hT.kk.own (P, 8 * cap) (by simp), ?_⟩
  have : 0 < lanes * steps m := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  omega

/-- The windows and `virt`'s zeros through a step whose writes miss both buffers. -/
theorem tkWords {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp P : BitVec 64}
    {cap : Nat} {L : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hT : TK D m G Q Wp P cap L bs d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hW : ∀ a, X a → InRange Wp (16 * ncol m) a → False) (hP : ∀ a, X a → InRange P (8 * cap) a → False) :
    WinsW d'.dmem Wp (winV m Q P lanes true (nSpare (nv m) (steps m))) (ncol m) ∧
      ∀ t < lanes * steps m, word d'.dmem (P + BitVec.ofNat 64 (8 * t)) = 0 := by
  obtain ⟨wO, wn, pO, pn⟩ := tkBufs h hT
  obtain ⟨-, -, -, wnw, -, -⟩ := wO.2 wn
  obtain ⟨-, -, -, pnw, -, -⟩ := pO.2 pn
  have kw := bufKeep wnw hf hW
  have kp := bufKeep pnw hf hP
  have hc := hT.capB
  refine ⟨fun c hc' => ?_, fun t ht => ?_⟩
  · have e1 := kw (2 * c) (by omega)
    have e2 := kw (2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e1
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e2
    rw [e1, e2]
    exact hT.win c hc'
  · rw [kp t (by omega)]
    exact hT.pZ t ht

/-- **A step writing only the frame's top** keeps `TK`, given the words `L'`. -/
theorem TK.step {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp P : BitVec 64}
    {cap : Nat} {L L' : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hT : TK D m G Q Wp P cap L bs d) (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem)
    (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752)) (hw : WordsAt d'.dmem (F m) (LV m G Q Wp P cap ++ L')) :
    TK D m G Q Wp P cap L' bs d' := by
  obtain ⟨wO, wn, pO, pn⟩ := tkBufs h hT
  have b0m := (reg0 h).1
  have fr : ∀ (b : BitVec 64) (nb : Nat), Own m d.dmem b nb → ∀ a, InRange (B0 m) 752 a → InRange b nb a → False :=
    fun b nb bO a ha hb => by
      have := mapAt (b0m.mono (by decide)) ha
      rw [bO.none hb] at this
      exact absurd this (by decide)
  obtain ⟨hw', hp'⟩ := tkWords h hT hf (fr _ _ wO) (fr _ _ pO)
  exact ⟨hw, hw', hT.capB, hp', MK.step h hT.kk cf hkd (by simp [bs3]) (by simp [bs3]) own0
    (fun h' => absurd rfl h') (fun h' => absurd rfl h') hf fun a ha => .inl ha⟩

/-- **Through a nonnull `__rust_alloc`** of `n > 0` bytes from the frame: `TK` gains the block. -/
theorem TK.alloc {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp P : BitVec 64}
    {cap : Nat} {L : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hT : TK D m G Q Wp P cap L bs d) (hLo : ∀ p ∈ L, 16 ≤ p.1 ∧ p.1 ≤ 744) (hsp : rspOf d = R 752 m)
    {n : Nat} (hn : RustAlloc.sizeOf d = n) (hn0 : n ≠ 0) (hq : NonNull RustAlloc.Post d d') :
    TK D m G Q Wp P cap L (bs ++ [(reg d' .rax, n)]) d' ∧ (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  obtain ⟨wO, wn, pO, pn⟩ := tkBufs h hT
  obtain ⟨mk', fw', hcs⟩ := MK.alloc h hT.kk (by simp [bs3]) (by simp [bs3]) hT.fw
    (fun p hp => (List.mem_append.mp hp).elim (lv_off p) (hLo p)) hsp hn hn0 hq
  obtain ⟨⟨-, hok, -⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok h0
  rw [hn] at hF hfr
  rw [(rstk h).atCall hsp] at hfr
  have ab : ∀ (b : BitVec 64) (nb : Nat), Own m d.dmem b nb → nb ≠ 0 → ∀ a,
      (InRange (reg d' .rax) n a ∨ InRange base size a ∨ InRange (WR 752 m) (stack + 32) a) → InRange b nb a →
        False := fun b nb bO hnb a hx hb => by
    obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 hnb
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (mapAt bm hb) hx
    · exact apX bg bnw base_nw hb hx
    · have hm' := mapAt (h.wMap.mono (by omega)) (wrW h hx)
      rw [bO.none hb] at hm'
      exact absurd hm' (by decide)
  obtain ⟨hw', hp'⟩ := tkWords h hT hfr (ab _ _ wO wn) (ab _ _ pO pn)
  refine ⟨⟨fw', hw', hT.capB, hp', ?_⟩, hcs⟩
  rw [List.append_assoc] at mk' ⊢
  exact mk'

/-- A buffer of `bs`'s words through a step writing the frame's top only. -/
theorem TK.stepBuf {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp P : BitVec 64}
    {cap : Nat} {L : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hT : TK D m G Q Wp P cap L bs d) (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752)) {b : BitVec 64}
    {nb : Nat} (hb : (b, nb) ∈ bs) :
    ∀ i, 8 * i + 8 ≤ nb → word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  have bO := hT.kk.own (b, nb) (by simp [hb])
  obtain ⟨-, -, -, bnw, -, -⟩ := bO.2 (by omega)
  refine bufKeep bnw hf (fun a ha hb' => ?_) i hi
  have := mapAt ((reg0 h).1.mono (by decide)) ha
  rw [bO.none hb'] at this
  exact absurd this (by decide)

/-- A buffer of `bs`'s words through a nonnull `__rust_alloc` from the frame. -/
theorem TK.allocBuf {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp P : BitVec 64}
    {cap : Nat} {L : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hT : TK D m G Q Wp P cap L bs d) (hsp : rspOf d = R 752 m) (hq : NonNull RustAlloc.Post d d') {b : BitVec 64}
    {nb : Nat} (hb : (b, nb) ∈ bs) :
    ∀ i, 8 * i + 8 ≤ nb → word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  have bO := hT.kk.own (b, nb) (by simp [hb])
  obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 (by omega)
  obtain ⟨⟨-, hok, -⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok h0
  rw [(rstk h).atCall hsp] at hfr
  refine bufKeep bnw hfr (fun a hx hb' => ?_) i hi
  rcases hx with hx | hx | hx
  · exact RustAlloc.not_fresh hF (mapAt bm hb') hx
  · exact apX bg bnw base_nw hb' hx
  · have hm' := mapAt (h.wMap.mono (by omega)) (wrW h hx)
    rw [bO.none hb'] at hm'
    exact absurd hm' (by decide)

omit [AllocModel] [XHostV] in
/-- The inputs' (or outputs') words through a step keeping the buffer's words. -/
theorem inAt_keep {V : Vals} {m : MachineData} {d d' : DataMem} {I : BitVec 64} (hI : InAt V m d I)
    (hk : ∀ i, 8 * i + 8 ≤ 200 * nrows m →
      word d' (I + BitVec.ofNat 64 (8 * i)) = word d (I + BitVec.ofNat 64 (8 * i))) :
    InAt V m d' I := fun x hx l hl => by
  rw [show 200 * x + 8 * l = 8 * (25 * x + l) by omega, hk _ (by unfold lanes at hl; omega),
    ← show 200 * x + 8 * l = 8 * (25 * x + l) by omega]
  exact hI x hx l hl

omit [AllocModel] [XHostV] in
/-- Two buffers of a `Disj` list, one in each part. -/
theorem disj_app {A B : List (BitVec 64 × Nat)} (hd : Disj (A ++ B)) {x y : BitVec 64 × Nat} (hx : x ∈ A)
    (hy : y ∈ B) (h1 : x.2 ≠ 0) (h2 : y.2 ≠ 0) : Apart x.1 x.2 y.1 y.2 :=
  (List.pairwise_append.mp hd).2.2 x hx y hy h1 h2

/-- **A step writing a buffer `(b, nb)` of `bs` and bytes of the window that were data memory at the entry** (a
callee's stack): `TK`, given the frame's words. -/
theorem TK.write {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {G Q Wp P : BitVec 64}
    {cap : Nat} {L L' : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {d d' : MachineData}
    (hT : TK D m G Q Wp P cap L bs d) (hcf : CallFrame m (F m) (ws m) d')
    (hw : WordsAt d'.dmem (F m) (LV m G Q Wp P cap ++ L')) (hkd : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) {b : BitVec 64} {nb : Nat} (hb : (b, nb) ∈ bs)
    (hX : ∀ a, X a → InRange b nb a ∨ (InRange (W D m) (wN D) a ∧ (m.dmem.get? a).isSome)) :
    TK D m G Q Wp P cap L' bs d' := by
  have bO := hT.kk.own (b, nb) (List.mem_append_right _ hb)
  have miss : ∀ c ∈ bs3 m G Q Wp ++ [(P, 8 * cap)], ∀ a, X a → InRange c.1 c.2 a → False := by
    intro c hc a hx hin
    have cO := hT.kk.own c (List.mem_append_left _ hc)
    have hc0 : c.2 ≠ 0 := by intro h0; unfold InRange at hin; omega
    rcases hX a hx with hb' | ⟨-, hs⟩
    · have hb0 : nb ≠ 0 := by intro h0; unfold InRange at hb'; omega
      obtain ⟨-, -, -, cnw, -, -⟩ := cO.2 hc0
      obtain ⟨-, -, -, bnw, -, -⟩ := bO.2 hb0
      exact apX (disj_app hT.kk.dj hc hb hc0 hb0) cnw bnw hin hb'
    · rw [cO.none hin] at hs
      exact absurd hs (by decide)
  have nreg : ∀ a, X a → ¬InRange base size a := fun a hx hr => by
    rcases hX a hx with hb' | ⟨hw', -⟩
    · have hb0 : nb ≠ 0 := by intro h0; unfold InRange at hb'; omega
      obtain ⟨-, -, -, bnw, bg, -⟩ := bO.2 hb0
      exact apX bg bnw base_nw hb' hr
    · exact apX (h.wG.mono (by omega) (Nat.le_refl _)) (h.wNw.mono (by omega)) base_nw hw' hr
  have hl : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => nreg _ hx (by
    rw [inRange_iff base_nw, toNat_add_ofNat _ _ (by have := base_nw; unfold NoWrap at this; omega)]; omega)
  obtain ⟨hw', hp'⟩ := tkWords h hT hf (miss (Wp, 16 * ncol m) (by simp [bs3])) (miss (P, 8 * cap) (by simp))
  have gO := hT.kk.own (G, 8 * gpn m) (by simp [bs3])
  have qO := hT.kk.own (Q, 8 * qn m) (by simp [bs3])
  refine ⟨hw, hw', hT.capB, hp', hcf, fun c hc => (hT.kk.own c hc).keep (fun _ => hl _) hkd, hT.kk.dj,
    fun i hi => ?_, fun j hj => ?_, ⟨(hT.kk.kp.fr.trans hf).mono fun a ha => ha.elim id fun hx => ?_,
      fun q hq => (hl q).trans (hT.kk.kp.lv q hq)⟩⟩
  · obtain ⟨-, -, -, gnw, -, -⟩ := gO.2 (by omega)
    rw [bufKeep gnw hf (miss (G, 8 * gpn m) (by simp [bs3])) i (by omega)]
    exact hT.kk.gV i hi
  · obtain ⟨-, -, -, qnw, -, -⟩ := qO.2 (by omega)
    rw [bufKeep qnw hf (miss (Q, 8 * qn m) (by simp [bs3])) j (by omega)]
    exact hT.kk.qZ j hj
  · rcases hX a hx with hb' | ⟨hw'', -⟩
    · exact .inr (.inr (bO.none hb'))
    · exact .inl hw''

/-- `MK` with an empty buffer added. -/
theorem MK.add0 {D : Nat} {m : MachineData} {G Q : BitVec 64} {bs : List (BitVec 64 × Nat)} {d : MachineData}
    (hk : MK D m G Q bs d) : MK D m G Q (bs ++ [(8#64, 0)]) d := by
  refine ⟨hk.cf, fun b hb => ?_, List.pairwise_append.mpr ⟨hk.dj, List.pairwise_singleton _ _, fun a _ b hb _ h2 => ?_⟩,
    hk.gV, hk.qZ, hk.kp⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact hk.own b hb
    · rw [List.mem_singleton] at hb
      subst hb
      exact own0
  · rw [List.mem_singleton] at hb
    subst hb
    exact absurd rfl h2

/-- `TK` with an empty buffer added. -/
theorem TK.add0 {D : Nat} {m : MachineData} {G Q Wp P : BitVec 64} {cap : Nat} {L : List (Nat × BitVec 64)}
    {bs : List (BitVec 64 × Nat)} {d : MachineData} (hT : TK D m G Q Wp P cap L bs d) :
    TK D m G Q Wp P cap L (bs ++ [(8#64, 0)]) d := by
  refine ⟨hT.fw, hT.win, hT.capB, hT.pZ, ?_⟩
  have := hT.kk.add0
  rwa [List.append_assoc] at this

end

end

end X86.Pilot.LayoutBuild
