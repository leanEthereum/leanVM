module

public import X86.Pilot.ToBytesInsGrow
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: `grow_one` on `distinct`

`growPre`: `grow_one`'s precondition at the call (`distinct`'s header at `fa m 144`, RSP at `fa m 8`). `growBuf`: the
moved block owned. `room`: `A161` to `A170`.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.GrowKit

@[expose] public section

section
variable [AllocModel]

/-- `grow_one`'s window in the frame's terms. -/
theorem growW {m d : MachineData} (h : Win G m) (hsp : rspOf d = fa m 8) :
    GrowOne.W d = Wc G m + BitVec.ofNat 64 32 ∧ (GrowOne.W d).toNat = (B G m).toNat - (stack + 208) := by
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  have hs := h.sp
  have gc : G.c = 264 := rfl
  rw [gc] at hs
  have e8 : (fa m 8).toNat = (B G m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hB, hE])
  have hw : (GrowOne.W d).toNat = (B G m).toNat - (stack + 208) := by
    unfold GrowOne.W
    rw [toNat_below (by rw [hsp, e8]; omega_only [hB, hs]), hsp, e8]
    omega_only []
  refine ⟨BitVec.eq_of_toNat_eq ?_, hw⟩
  rw [hw, toNat_add_ofNat _ _ (by omega_only [hW, hE])]
  omega_only [hB, hW, hs]

/-- **`grow_one`'s precondition** on `distinct` at the call. -/
theorem growPre {m d : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} {c q : BitVec 64} {p : Nat}
    {dl : List Nat} (h : Win G m) (hM : Mid G ws m bs d) (h144 : word d.dmem (fa m 144) = c)
    (h152 : word d.dmem (fa m 152) = q) (hsp : rspOf d = fa m 8) (hdi : d.regs.get64 .rdi = fa m 144)
    (hdv : DV m p c q dl d.dmem) (hc : c.toNat ≤ 256) : GrowOne.PreNN 8 8 d := by
  obtain ⟨hB, hW, hE, hal, -⟩ := gT h
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT h (Kept.refl m.dmem)
  obtain ⟨eW, hWd⟩ := growW h hsp
  have hs := h.sp
  have wM := h.wMap
  have wN := h.wNw
  have wG := h.wG
  have gc : G.c = 264 := rfl
  rw [gc] at hs wM wN wG
  unfold Apart at fG wG
  unfold NoWrap at wN
  have hself : GrowOne.selfOf d = fa m 144 := hdi
  have hcap : GrowOne.capOf d = c.toNat := by unfold GrowOne.capOf; rw [hself, h144]
  have hptr : GrowOne.ptrOf d = q := by unfold GrowOne.ptrOf; rw [hself, ← add_ofNat_add]; exact h152
  obtain ⟨sM, sN, se⟩ := fpart h hk (o := 144) (l := 16) (by decide) (by decide)
  obtain ⟨sM0, -, -⟩ := fpart h (Kept.refl m.dmem) (o := 144) (l := 16) (by decide) (by decide)
  have e8 : (fa m 8).toNat = (B G m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hB, hE])
  have wM0 : Mapped m.dmem (GrowOne.W d) (stack + 224) := by rw [eW]; exact wM.shift (by omega_only [])
  refine ⟨⟨by rw [hcap]; have := hdv.cap; omega, by rw [hsp, e8]; omega_only [hB, hs],
    by rw [hsp, e8]; omega_only [hal],
    wM0.of_kept hk, by unfold NoWrap; rw [hWd]; omega_only [hB, hE, hs], ?_, by rw [hself]; exact sM,
    by rw [hself]; exact sN, ?_, ?_, fun h0 => ?_, ?_⟩, ?_⟩
  · unfold Apart; rw [hWd]; omega_only [wG, hB, hW, hs]
  · rw [hself]; unfold Apart; rw [se]; omega_only [fG]
  · rw [hself]; unfold Apart; rw [se, hWd]; omega_only [hB, hs]
  · rw [hcap] at h0
    rw [hptr, hcap, hself]
    have hb := hdv.buf h0
    have aW := hb.apart (o := 0) (l := c.toNat * 8) (by omega) (by omega) wM0 (by omega_only [])
    have aS := hb.apart (o := 0) (l := c.toNat * 8) (by omega) (by omega) sM0 (by decide)
    rw [BitVec.add_zero] at aW aS
    exact ⟨hb.nz, hb.lv, hb.map, hb.nw, hb.reg, aW, aS⟩
  · rw [hM.cf.df]; exact h.df
  · unfold GrowOne.newCap
    rw [hcap]
    have := GrowAmortized.minNZ_le 8
    omega

theorem vNw {m : MachineData} (h : Win G m) : NoWrap (V G m) 24 := by
  obtain ⟨hB, -, hE, -, hV⟩ := gT h
  unfold NoWrap
  omega_only [hB, hE, hV]

/-- **`distinct` through a change** in bytes that were data memory at the entry, off the output vector's header and
the registry. -/
theorem DV.keepF {m : MachineData} {d d' : DataMem} {p : Nat} {c q : BitVec 64} {dl : List Nat} (h : Win G m)
    (hdv : DV m p c q dl d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hX : ∀ x, X x → (m.dmem.get? x).isSome ∧ ¬InRange (V G m) 24 x ∧ ¬InRange base size x) :
    DV m p c q dl d' := by
  have hnq : c.toNat ≠ 0 → ∀ t < c.toNat * 8, ¬X (q + BitVec.ofNat 64 t) := fun h0 t ht hx => by
    have := (hX _ hx).1
    rw [(hdv.buf h0).fresh t ht] at this
    exact absurd this (by decide)
  have hV : ∀ t < 24, ¬X (V G m + BitVec.ofNat 64 t) := fun t ht hx => (hX _ hx).2.1 (inRange_self (vNw h) ht)
  have hwV : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [← add_ofNat_add]; exact hV _ (by omega)
  have hcw : capW d' (V G m) = capW d (V G m) := by
    have := hwV 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW; rw [this]
  have hpw : ptrW d' (V G m) = ptrW d (V G m) := hwV 8 (by decide)
  have hg : ∀ t < size, ¬X (base + BitVec.ofNat 64 t) := fun t ht hx =>
    (hX _ hx).2.2 (inRange_self base_nw ht)
  refine ⟨hdv.le, hdv.cap, fun h0 => ?_, fun j hj => ?_⟩
  · have hb := hdv.buf h0
    refine ⟨hb.nz, by rw [MallocKit.live_eq hf hg]; exact hb.lv, hb.map.of_kept hk, hb.nw, hb.reg, hb.fresh,
      fun h1 => ?_⟩
    rw [hcw, hpw] at *
    exact hb.out h1
  · have hle := hdv.le
    have hc0 : c.toNat ≠ 0 := by omega
    rw [hf.word fun t ht => by rw [← add_ofNat_add]; exact hnq hc0 _ (by omega)]
    exact hdv.el j hj

/-- **`distinct` through a walk** writing region 0 only, between the callee's return address and the pushes, off the
vector's header. -/
theorem DV.walk0 [Labels] {m d : MachineData} {p : Nat} {c q : BitVec 64} {dl : List Nat} (h : Win G m)
    (hdv : DV m p c q dl d.dmem) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : R[0]? = some (B G m, 288)) (hl : limOk lim = true) : DV m p c q dl st.data.dmem := by
  have hf := frR hm hwf hw (r := 0) hr (List.all_eq_true.mpr fun p hp => by
    simp only [beq_iff_eq]
    exact (limOk_mem hl hp).1)
  refine hdv.keepF h hf (hm.kept hwf) fun x ⟨p, hp, h1, h2⟩ => ?_
  obtain ⟨-, l1, l2, l3⟩ := limOk_mem hl hp
  obtain ⟨-, a, b, c⟩ := inWinT h (q := x) (by omega) (by omega) (by omega)
  exact ⟨a, b, c⟩

end

end

end X86.Pilot.ToBytes
