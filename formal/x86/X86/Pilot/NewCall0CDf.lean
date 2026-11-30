module

public import X86.Pilot.NewCall0CSteps44
public import X86.Pilot.NewCall0CSd3

/-!
# `New_call`: what the cuts past `try_map` keep through a layout's `free`

`free` of layout `t`'s offsets block (`lay_fb`: fresh since the head, live): the summary (`GM.free`), the copy
(`CV.free`), another layout apart from it (`lay_free`), the layouts' apartness (`lap_keep`), `MB`, and memory as at
`layout_of`'s return off `LoX` (`lox_free`: the block was not data memory at `try_map`'s call, so neither at
`layout_of`'s return).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit X86.Pilot.NewCall0CSteps21
  X86.Pilot.NewCall0CSteps23

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The layouts' apartness through a change** missing frame `2256..2352`. -/
theorem lap_keep (hpre : Pre m) {m2 : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → ¬((R m).toNat + 2256 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2352))
    {j : Nat} (h : TryMapLv.LAp m2 d (vA m 2256) j) : TryMapLv.LAp m2 d' (vA m 2256) j := by
  have kw : ∀ t < 3, word d' (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8) =
      word d (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8) := fun t ht => by
    rw [vA_add, vA_add]
    exact fw_keep hpre hf (by omega) fun q hq => by have := hX q hq; omega
  intro t ht t' ht' hj hn hn'
  rw [kw t ht, kw t' (by omega)]
  exact h t ht t' ht' hj hn hn'

omit [AllocModel] in
theorem lap_mono {m2 : MachineData} {d : DataMem} {a : BitVec 64} {j j' : Nat} (h : TryMapLv.LAp m2 d a j)
    (hj : j ≤ j') : TryMapLv.LAp m2 d a j' := fun t ht t' ht' hj' => h t ht t' ht' (by omega)

/-- **A layout's offsets block** (not empty): fresh since the head (not data memory at `try_map`'s call), live. -/
theorem lay_fb {m2 : MachineData} {d : DataMem} {a : BitVec 64} {t : Nat} (hk2 : Kept d0 m2.dmem)
    (h : TryMap.LayAt m2 d a t) (hv : TryMapLv.LvL m2 d a t) (hn : TryMap.nT m2 t ≠ 0) :
    FB d0 d (word d (a + BitVec.ofNat 64 8)) (8 * TryMap.nT m2 t) := by
  obtain ⟨-, -, pnw, pm, pap, pf⟩ := h.2.2.2.2.1 hn
  refine ⟨by omega, pnw, pm, pap, fun j hj => ?_, hv hn⟩
  cases e : d0.get? (word d (a + BitVec.ofNat 64 8) + BitVec.ofNat 64 j) with
  | none => rfl
  | some _ =>
    have := hk2 _ (by rw [e]; rfl)
    rw [pf j hj] at this
    cases this

variable [XHost]

omit [XHost] in
/-- `free`'s writes are outside the frame from 16. -/
theorem ffr_out (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {p q : BitVec 64} {N : Nat}
    (hp : ∀ j < N, d0.get? (p + BitVec.ofNat 64 j) = none) (hq : FFr m p N q) :
    q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := by
  rcases ffr_fr hpre hq with h | h | h
  · rcases fresh_out hpre hB hp h with h | h
    · exact .inl (by omega)
    · exact .inr h
  · exact .inl h
  · exact .inr h

/-- **The summary through a `free`** of a block apart from its own. -/
theorem GM.free (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {pt : List E} {d d' : DataMem}
    (h : GM m i d0 pt d) {p : BitVec 64} {N : Nat} (hp : FB d0 d p N)
    (hapP : capAt d (vA m 360) ≠ 0 → Apart p N (ptrAt d (vA m 360)) (capAt d (vA m 360) * 16))
    (hapR : Apart p N (word d (vA m 344)) 48) (hf : SameOutside d d' (FFr m p N))
    (hs : ∀ q, ¬InRange p N q → (d.get? q).isSome → (d'.get? q).isSome)
    (hlv : ∀ q, q ≠ p → live d' q = live d q) : GM m i d0 pt d' := by
  have hfc : SameOutside d d'
      fun q => InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat :=
    hf.mono fun q hq => ffr_fr hpre hq
  have kw : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → word d' (vA m o) = word d (vA m o) :=
    fun o h1 h2 => fw_free hpre hB hp.fresh hfc h1 h2
  obtain ⟨hc, hpp, hl⟩ := hdr_eq (m := m) (d := d) (d' := d') (o := 360) (o' := 360)
    (kw 360 (by decide) (by decide)) (kw 368 (by decide) (by decide)) (kw 376 (by decide) (by decide))
  have h344 := kw 344 (by decide) (by decide)
  have kf : ∀ {b : BitVec 64} {n : Nat}, FB d0 d b n → Apart p N b n → ∀ o, o + 8 ≤ n →
      word d' (b + BitVec.ofNat 64 o) = word d (b + BitVec.ofNat 64 o) := by
    intro b n hF ha o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    have hn := ffr_nin hpre hB hp.nw hF ha hq
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => hn ?_
    rw [inRange_iff hnw]
    omega
  refine ⟨h.rp, ⟨hl.trans h.vg.len, by rw [hc]; exact h.vg.le, by rw [hc]; exact h.vg.cap, fun h0 => ?_,
    fun h0 => ?_⟩, ?_, fun h0 => ?_, (kw 336 (by decide) (by decide)).trans h.w336,
    (kw 352 (by decide) (by decide)).trans h.w352, fun k hk => ?_,
    by rw [h344]; exact fb_free h.blk hp hapR.symm hs hlv, (kw 384 (by decide) (by decide)).trans h.w384,
    (kw 392 (by decide) (by decide)).trans h.w392,
    (kw 56 (by decide) (by decide)).trans (h.w56.trans (kw 368 (by decide) (by decide)).symm),
    (kw 64 (by decide) (by decide)).trans h.w64, (kw 40 (by decide) (by decide)).trans h.w40⟩
  · rw [hc] at h0 ⊢
    rw [hpp]
    exact fb_free (h.vg.blk h0) hp (hapP h0).symm hs hlv
  · rw [hc] at h0
    rw [hpp]
    exact h.vg.nz h0
  · rw [hpp, elems_keep hf fun j hj hq => ?_]
    · exact h.el
    · have hle := h.vg.le
      have h0 : capAt d (vA m 360) ≠ 0 := by
        intro e
        rw [e] at hle
        have : pt.length = 0 := by omega
        rw [this] at hj
        omega
      have hnw := (h.vg.blk h0).nw
      unfold NoWrap at hnw
      refine ffr_nin hpre hB hp.nw (h.vg.blk h0) (hapP h0) hq ?_
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [hc] at h0 ⊢
    rw [hpp, h344]
    exact h.apR h0
  · rw [h344, kf h.blk hapR (8 * k) (by omega)]
    exact h.rw k hk

omit [XHost] in
/-- **The copy through a `free`** of a block apart from its own. -/
theorem CV.free (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {pt : List E} {c : Nat} {d d' : DataMem}
    (h : CV m d0 pt c d) {p : BitVec 64} {N : Nat} (hp : FB d0 d p N)
    (hapC : c ≠ 0 → Apart p N (word d (vA m 96)) (c * 16)) (hf : SameOutside d d' (FFr m p N))
    (hs : ∀ q, ¬InRange p N q → (d.get? q).isSome → (d'.get? q).isSome)
    (hlv : ∀ q, q ≠ p → live d' q = live d q) : CV m d0 pt c d' := by
  have hfc : SameOutside d d'
      fun q => InRange p N q ∨ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat :=
    hf.mono fun q hq => ffr_fr hpre hq
  have kw : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → word d' (vA m o) = word d (vA m o) :=
    fun o h1 h2 => fw_free hpre hB hp.fresh hfc h1 h2
  obtain ⟨hc', hp', -⟩ := hdr_eq (m := m) (d := d) (d' := d') (o := 360) (o' := 360)
    (kw 360 (by decide) (by decide)) (kw 368 (by decide) (by decide)) (kw 376 (by decide) (by decide))
  have h96 := kw 96 (by decide) (by decide)
  have h344 := kw 344 (by decide) (by decide)
  refine ⟨(kw 88 (by decide) (by decide)).trans h.len, h.le, h.cap, fun h0 => ?_, fun h0 => ?_, fun h0 h1 => ?_,
    fun h0 => ?_, ?_⟩
  · rw [h96]
    exact fb_free (h.blk h0) hp (hapC h0).symm hs hlv
  · rw [h96]
    exact h.nz h0
  · rw [hc'] at h1 ⊢
    rw [h96, hp']
    exact h.apP h0 h1
  · rw [h96, h344]
    exact h.apR h0
  · rw [h96, elems_keep hf fun t ht hq => ?_]
    · exact h.el
    · have h0 : c ≠ 0 := by
        have := h.le
        omega
      have hnw := (h.blk h0).nw
      unfold NoWrap at hnw
      refine ffr_nin hpre hB hp.nw (h.blk h0) (hapC h0) hq ?_
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by have := h.le; omega)]
      have := h.le
      omega

omit [XHost] in
/-- **Another layout through a `free`** of a block apart from its offsets: its words, its block, its liveness. -/
theorem lay_free (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {m2 : MachineData} (hk2 : Kept d0 m2.dmem)
    {d d' : DataMem} {p : BitVec 64} {N : Nat} (hp : FB d0 d p N)
    (hf : SameOutside d d' (FFr m p N)) (hs : ∀ q, ¬InRange p N q → (d.get? q).isSome → (d'.get? q).isSome)
    (hlv : ∀ q, q ≠ p → live d' q = live d q) {t : Nat} (ht : t < 3)
    (hap : TryMap.nT m2 t ≠ 0 →
      Apart p N (word d (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)) (8 * TryMap.nT m2 t))
    (h : TryMap.LayAt m2 d (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
      TryMapLv.LvL m2 d (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) :
    TryMap.LayAt m2 d' (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
      TryMapLv.LvL m2 d' (vA m 2256 + BitVec.ofNat 64 (32 * t)) t := by
  obtain ⟨hL, hV⟩ := h
  have hA : ∀ j < 32, ¬FFr m p N (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 j) := fun j hj hx => by
    rw [vA_add, vA_add] at hx
    have hq : (vA m (2256 + 32 * t + j)).toNat = (R m).toNat + (2256 + 32 * t + j) := r_off hpre (by omega)
    rcases ffr_out hpre hB hp.fresh hx with h | h <;> rw [hq] at h <;> omega
  have wa : ∀ o, o + 8 ≤ 32 → word d' (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 o) =
      word d (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun b hb hx => hA (o + b) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)
  have w0 : word d' (vA m 2256 + BitVec.ofNat 64 (32 * t)) = word d (vA m 2256 + BitVec.ofNat 64 (32 * t)) := by
    have := wa 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have w8 := wa 8 (by decide)
  obtain ⟨h0, h16, h24, hz, hnz, hw⟩ := hL
  refine ⟨⟨w0.trans h0, (wa 16 (by decide)).trans h16, (wa 24 (by decide)).trans h24, ?_, ?_, ?_⟩, fun hn => ?_⟩
  · rw [w8]
    exact hz
  · rw [w8]
    intro hn
    obtain ⟨p0, pa, pnw, -, pap, pf⟩ := hnz hn
    exact ⟨p0, pa, pnw, (fb_free (lay_fb hk2 ⟨h0, h16, h24, hz, hnz, hw⟩ hV hn) hp (hap hn).symm hs hlv).map, pap,
      pf⟩
  · rw [w8]
    intro j hj
    rw [← hw j hj]
    have hn : TryMap.nT m2 t ≠ 0 := by omega
    have hF := lay_fb hk2 ⟨h0, h16, h24, hz, hnz, hw⟩ hV hn
    have hnw := hF.nw
    unfold NoWrap at hnw
    exact hf.word fun b hb hx => ffr_nin hpre hB hp.nw hF (hap hn) hx (by
      rw [BitVec.add_assoc (word d (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)), ← BitVec.ofNat_add]
      exact inRange_add hF.nw (by omega))
  · show live d' (word d' (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)) = _
    rw [w8, hlv _ (TryMapLv.ne_of_apart (hap hn) hp.pos (by omega)).symm]
    exact hV hn

omit [XHost] in
/-- **Memory as at `layout_of`'s return off `LoX` through a `free`** of a block not data memory at `try_map`'s
call. -/
theorem lox_free (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {d1 : DataMem} {m2 : MachineData}
    (hT : TmIn m d1 m2) {d d' : DataMem} (hL : SameOutside d1 d (LoX m d1)) {p : BitVec 64} {N : Nat}
    (hp : FB d0 d p N) (hpf : ∀ j < N, m2.dmem.get? (p + BitVec.ofNat 64 j) = none)
    (hf : SameOutside d d' (FFr m p N)) : SameOutside d1 d' (LoX m d1) :=
  (hL.trans hf).mono fun q hq => hq.elim id fun h => by
    rcases h with h | h | h
    · refine .inr (.inr (.inr ?_))
      cases e : d1.get? q with
      | none => rfl
      | some v =>
        exfalso
        have hnx : ¬LoX m d1 q := by
          rintro (hx | hx | hx | hx)
          · exact fresh_Z hpre hB hp.fresh h ⟨hx.1, by omega⟩
          · exact fresh_Z hpre hB hp.fresh h ⟨by
              obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
              have hK : KS = 65536 := rfl
              omega_only [hx, g0, g2, g3, hK], hx.2⟩
          · exact nin_blk hpre hB hp (.inr (.inl hx)) h
          · rw [e] at hx
            cases hx
        have := hT.k q hnx
        obtain ⟨u, hu, rfl⟩ := TryMap.inR_ex h
        rw [hpf u hu, e] at this
        cases this
    · exact .inr (.inr (.inl h))
    · exact .inl ⟨h.1, by omega⟩

end

end X86.Pilot.NewCall0CCuts
