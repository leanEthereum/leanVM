module

public import X86.Pilot.ToBytesInsPlace

/-!
# `write_phase`: `memmove` within `distinct`

`movePre`: `memmove(q + 8 (pos + 1), q + 8 pos, 8 (len - pos))`'s precondition, the block's end below `2 ^ 64`
(`htop`: the slice's end an address). `afterMove`: `Mid`, the block, and its words after the move.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg

@[expose] public section

section
variable [AllocModel]

theorem zoneT {m d : MachineData} (h : Win G m) (hsp : rspOf d = fa m 8) :
    Memcpy.zone d = Wc G m + BitVec.ofNat 64 (stack + 208) ∧
      (Memcpy.zone d).toNat = (B G m).toNat - 32 := by
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  have hs := h.sp
  have gc : G.c = 264 := rfl
  rw [gc] at hs
  have e8 : (fa m 8).toNat = (B G m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hB, hE])
  have hz : (Memcpy.zone d).toNat = (B G m).toNat - 32 := by
    unfold Memcpy.zone
    rw [toNat_below (by rw [hsp, e8]; omega_only [hB, hs]), hsp, e8]
    omega_only []
  refine ⟨BitVec.eq_of_toNat_eq ?_, hz⟩
  rw [hz, toNat_add_ofNat _ _ (by omega_only [hW, hE, hB, hs])]
  omega_only [hB, hW, hs]

/-- **`memmove`'s precondition** for the shift of `distinct`'s words `[pos, len)` one place up. -/
theorem movePre {m d : MachineData} {q : BitVec 64} {n pos len : Nat} (h : Win G m) (hk : Kept m.dmem d.dmem)
    (hdf : d.df = m.df) (hb : Buf m d.dmem q n) (hl : 8 * (len + 1) ≤ n) (hpl : pos < len)
    (htop : q.toNat + n < 2 ^ 64) (hsp : rspOf d = fa m 8)
    (hdi : reg d .rdi = q + BitVec.ofNat 64 (8 * pos + 8)) (hsi : reg d .rsi = q + BitVec.ofNat 64 (8 * pos))
    (hdx : (reg d .rdx).toNat = 8 * (len - pos)) : Memmove.Pre d := by
  obtain ⟨hB, hW, hE, hal, -⟩ := gT h
  obtain ⟨eZ, hz⟩ := zoneT h hsp
  have hs := h.sp
  have wM := h.wMap
  have wN := h.wNw
  have gc : G.c = 264 := rfl
  rw [gc] at hs wM wN
  have e8 : (fa m 8).toNat = (B G m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hB, hE])
  have zM : Mapped m.dmem (Memcpy.zone d) 48 := by rw [eZ]; exact wM.shift (by omega_only [])
  have hnw := hb.nw
  unfold NoWrap at hnw
  have aD := hb.apart (o := 8 * pos + 8) (l := 8 * (len - pos)) (by omega) (by omega) zM (by decide)
  have aS := hb.apart (o := 8 * pos) (l := 8 * (len - pos)) (by omega) (by omega) zM (by decide)
  obtain ⟨dM, dN, -⟩ := hb.slot (o := 8 * pos + 8) (l := 8 * (len - pos)) (by omega) (by omega)
  obtain ⟨sM, sN, -⟩ := hb.slot (o := 8 * pos) (l := 8 * (len - pos)) (by omega) (by omega)
  have hd : Memcpy.dst d = q + BitVec.ofNat 64 (8 * pos + 8) := hdi
  have hs' : Memcpy.src d = q + BitVec.ofNat 64 (8 * pos) := hsi
  have hn : Memcpy.len d = 8 * (len - pos) := hdx
  refine ⟨by rw [hd, hn]; exact dM, by rw [hd, hn]; exact dN, by rw [hs', hn]; exact sM, by rw [hs', hn]; exact sN,
    by rw [hd, hn, toNat_add_ofNat _ _ (by omega)]; omega, by rw [hs', hn, toNat_add_ofNat _ _ (by omega)]; omega,
    zM.of_kept hk, ?_, by rw [hd, hn]; exact aD, by rw [hs', hn]; exact aS, by rw [hsp, e8]; omega_only [hal],
    by rw [hdf]; exact h.df⟩
  unfold NoWrap
  rw [hz]
  omega_only [hB, hE, hs]

/-- **Past the move**: `Mid`, the block, the words below `pos` kept, those in `(pos, len]` the old ones one place
down. -/
theorem afterMove {m d d' : MachineData} {bs : List UInt8} {p len pos : Nat} {c q : BitVec 64} (h : Win G m)
    (hM : Mid G (ws131 m p c q len) m bs d) (hb : Buf m d.dmem q (c.toNat * 8)) (hl : len + 1 ≤ c.toNat)
    (hpl : pos < len) (hsp : rspOf d = fa m 8) (hdi : reg d .rdi = q + BitVec.ofNat 64 (8 * pos + 8))
    (hsi : reg d .rsi = q + BitVec.ofNat 64 (8 * pos)) (hdx : (reg d .rdx).toNat = 8 * (len - pos))
    (hQ : Memmove.Post d d') :
    Mid G (ws131 m p c q len) m bs d' ∧ Buf m d'.dmem q (c.toNat * 8) ∧
      (∀ j < pos, word d'.dmem (q + BitVec.ofNat 64 (8 * j)) = word d.dmem (q + BitVec.ofNat 64 (8 * j))) ∧
      ∀ j, pos < j → j ≤ len →
        word d'.dmem (q + BitVec.ofNat 64 (8 * j)) = word d.dmem (q + BitVec.ofNat 64 (8 * (j - 1))) := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  obtain ⟨eZ, hz⟩ := zoneT h hsp
  have hk0 := hM.cf.kept
  have hv := hM.vec
  obtain ⟨fM, fN, fG⟩ := frameT h (Kept.refl m.dmem)
  have hs := h.sp
  have wM := h.wMap
  have wN := h.wNw
  have wG := h.wG
  have gc : G.c = 264 := rfl
  rw [gc] at hs wM wN wG
  unfold NoWrap at wN fN
  unfold Apart at fG wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hnw := hb.nw
  unfold NoWrap at hnw
  have hrg := hb.reg
  unfold Apart at hrg
  obtain ⟨hbytes, -, hf, hsv⟩ := hQ
  have hd : Memcpy.dst d = q + BitVec.ofNat 64 (8 * pos + 8) := hdi
  have hs' : Memcpy.src d = q + BitVec.ofNat 64 (8 * pos) := hsi
  have hn : Memcpy.len d = 8 * (len - pos) := hdx
  rw [hd, hn] at hf
  rw [hd, hs', hn] at hbytes
  have eD : (q + BitVec.ofNat 64 (8 * pos + 8)).toNat = q.toNat + (8 * pos + 8) := toNat_add_ofNat _ _ (by omega)
  have dN : NoWrap (q + BitVec.ofNat 64 (8 * pos + 8)) (8 * (len - pos)) := by unfold NoWrap; rw [eD]; omega
  have zN : NoWrap (Memcpy.zone d) 40 := by unfold NoWrap; rw [hz]; omega_only [hB, hE, hs]
  -- a byte the move writes: in the block, or the red zone
  have hdst : ∀ x, InRange (q + BitVec.ofNat 64 (8 * pos + 8)) (8 * (len - pos)) x → InRange q (c.toNat * 8) x :=
    fun x hx => by
      rw [inRange_iff dN, eD] at hx
      rw [inRange_iff hb.nw]
      omega
  have hzM : ∀ x, InRange (Memcpy.zone d) 40 x → (m.dmem.get? x).isSome ∧ Xf G m x ∧ ¬InRange (V G m) 24 x ∧
      ¬InRange base size x := fun x hx => by
    rw [inRange_iff zN, hz] at hx
    have ex : Wc G m + BitVec.ofNat 64 (x.toNat - (Wc G m).toNat) = x := BitVec.eq_of_toNat_eq
      (by rw [toNat_add_ofNat _ _ (by omega_only [hx, hB, hW, hE, hs])]; omega_only [hx, hB, hW, hs])
    refine ⟨by rw [← ex]; exact wM _ (by omega_only [hx, hB, hW, hs]), .inl ?_, fun hv' => ?_, fun hg => ?_⟩
    · rw [gc, inRange_iff (by omega_only [wN])]
      omega_only [hx, hB, hW, hs]
    · rw [inRange_iff (vNw h), hV] at hv'
      omega_only [hv', hx, hB, hs]
    · rw [inRange_iff b0] at hg
      omega_only [hg, hx, wG, hB, hW, hs]
  have hX : ∀ x, (InRange (q + BitVec.ofNat 64 (8 * pos + 8)) (8 * (len - pos)) x ∨
      InRange (Memcpy.zone d) 40 x) → Xf G m x ∧ ¬InRange (V G m) 24 x ∧
      (capW d.dmem (V G m) ≠ 0 → ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x) := fun x hx =>
    hx.elim (fun hx => hb.xf h hv (hdst x hx)) fun hx =>
      let ⟨a, b, c, _⟩ := hzM x hx
      ⟨b, c, fun _ => fresh_not hv.fresh a⟩
  have hreg : ∀ t < size,
      ¬(InRange (q + BitVec.ofNat 64 (8 * pos + 8)) (8 * (len - pos)) (base + BitVec.ofNat 64 t) ∨
      InRange (Memcpy.zone d) 40 (base + BitVec.ofNat 64 t)) := fun t ht hx => by
    have et : (base + BitVec.ofNat 64 t).toNat = base.toNat + t := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx
    · have := hdst _ hx
      rw [inRange_iff hb.nw, et] at this
      omega_only [this, hrg, ht]
    · exact (hzM _ hx).2.2.2 (inRange_self base_nw ht)
  have hlvE := MallocKit.live_eq hf hreg
  have hfresh : ∀ x, (m.dmem.get? x).isSome → ¬InRange (q + BitVec.ofNat 64 (8 * pos + 8)) (8 * (len - pos)) x :=
    fun x hx hin => by rw [none_of_in hb.fresh (hdst x hin)] at hx; exact absurd hx (by decide)
  have hM' := Mid.keepG (hl := fun q _ => hlvE q) hM hf (hk0.trans hsv.2.1) hsv.2.2 hX (fun _ => hlvE _)
    fun x hx j hj hin => by
      have hoff : 16 ≤ x.1 ∧ x.1 + 8 ≤ 288 := by
        simp only [ws131, wsQ, ws102, wsB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ((((hx | hx | hx | hx | hx | hx | hx | hx) | hx) | hx | hx | hx | hx | hx | hx) | hx | hx) <;>
          subst hx <;> simp
      rw [← add_ofNat_add] at hin
      have e := toNat_add_ofNat (B G m) (x.1 + j) (by omega_only [hB, hE, hoff, hj])
      have hmx : (m.dmem.get? (B G m + BitVec.ofNat 64 (x.1 + j))).isSome := fM _ (by omega)
      rcases hin with hin | hin
      · exact hfresh _ hmx hin
      · rw [inRange_iff zN, hz, e] at hin
        omega_only [hin, hoff, hB, hs]
  have hwV : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (V G m + BitVec.ofNat 64 o) = word d.dmem (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj hx => (hX _ hx).2.1 (by rw [← add_ofNat_add]; exact inRange_self (vNw h) (by omega))
  have hcw : capW d'.dmem (V G m) = capW d.dmem (V G m) := by
    have := hwV 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW; rw [this]
  have hpw : ptrW d'.dmem (V G m) = ptrW d.dmem (V G m) := hwV 8 (by decide)
  obtain ⟨sM, -, -⟩ := hb.slot (o := 8 * pos) (l := 8 * (len - pos)) (by omega) (by omega)
  have hb' : Buf m d'.dmem q (c.toNat * 8) := ⟨hb.nz, by rw [hlvE]; exact hb.lv, hb.map.of_kept hsv.2.1, hb.nw,
    hb.reg, hb.fresh, fun h1 => by rw [hcw, hpw] at *; exact hb.out h1⟩
  obtain ⟨dM', -, -⟩ := hb'.slot (o := 8 * pos + 8) (l := 8 * (len - pos)) (by omega) (by omega)
  refine ⟨hM', hb', fun j hj => hf.word fun t ht hx => ?_, fun j hj1 hj2 => ?_⟩
  · rcases hx with hx | hx
    · have ex : (q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t).toNat = q.toNat + (8 * j + t) := by
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
      rw [inRange_iff dN, eD, ex] at hx
      omega
    · have := (hzM _ hx).1
      rw [← add_ofNat_add, hb.fresh _ (by omega)] at this
      exact absurd this (by decide)
  · have h1 := word_of_bytesOf hbytes sM dM' (o := 8 * (j - pos - 1)) (by omega)
    rw [← add_ofNat_add, ← add_ofNat_add, show 8 * pos + 8 + 8 * (j - pos - 1) = 8 * j by omega,
      show 8 * pos + 8 * (j - pos - 1) = 8 * (j - 1) by omega] at h1
    exact h1

end

end

end X86.Pilot.ToBytes
