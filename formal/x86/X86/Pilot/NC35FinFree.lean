module

public import X86.Pilot.NC35FinKit2

/-!
# `Terms::project`'s pool task (`New_call_35`): the frees' invariant

What the vector's move and the frees keep (`M846`), relative to the head's memory `d0`: the frame's words (the body's
table, the constants, the vector at 1696), only the stack, the registry and bytes fresh at `d0` written, `d0`'s data
memory and live entries, the row's block and words. A `free` of a block fresh at `d0` keeps it (`m846_free`).
-/

namespace X86.Pilot.NC35FinFree

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2

@[expose] public section

/-- The vector at frame 1696 and the runs' capacity at 480. -/
def wvT (m : MachineData) (rc rp : BitVec 64) : List (Nat × BitVec 64) :=
  [(480, ew m (tmP m) 64), (1696, rc), (1704, rp), (1712, nTW m)]

section
variable [XHostV] [AllocModel]

/-- **What the frees keep.** -/
structure M846 (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64) (d : DataMem) : Prop where
  ws : WordsAt d (G m) (tbl m t A)
  wv : WordsAt d (G m) (wvT m rc rp)
  cst : Cst m d
  fr : SameOutside d0 d (fun q => InRange (Z m) (stack + 8200) q ∨ InRange base size q ∨ d0.get? q = none)
  kp : Kept d0 d
  lv : ∀ q, (d0.get? q).isSome → live d q = live d0 q
  k0 : Kept m.dmem d0
  rcap : nT m ≤ rc.toNat
  r63 : rc.toNat * 16 < 2 ^ 63
  rb : rc ≠ 0 → NB d0 d rp (16 * rc.toNat)
  row : RowAt m d rp (V35 m t)

/-- **A `free` of a block fresh at `d0`** (apart from the row's block), its stack window below the frame. -/
theorem m846_free {m : MachineData} (hpre : Pre m) {t : Nat} {d0 d d' : DataMem} {A : Alc} {rc rp : BitVec 64}
    (h : M846 m t d0 A rc rp d) {p : BitVec 64} {n : Nat} {w : BitVec 64} {sz : Nat} (hn : 0 < n) (hpn : NoWrap p n)
    (hpf : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none)
    (hap : rc ≠ 0 → Apart rp (16 * rc.toNat) p n)
    (hw1 : (Z m).toNat ≤ w.toNat) (hw2 : w.toNat + sz ≤ (G m).toNat)
    (hf : SameOutside d d' (fun q => InRange p n q ∨ InRange base size q ∨ InRange w sz q))
    (hkept : ∀ q, ¬InRange p n q → (d.get? q).isSome → (d'.get? q).isSome)
    (hlive : ∀ q, q ≠ p → live d' q = live d q) : M846 m t d0 A rc rp d' := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk0 := h.k0
  unfold NoWrap at hpn
  have hinP : ∀ q, InRange p n q → d0.get? q = none := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := in_off hq; exact hpf i hi
  have hwin : ∀ q, InRange w sz q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := fun q hq => by
    rw [inRange_iff (by omega_only [hw2, g4, g0, g1, g5])] at hq; omega_only [hq, hw1, hw2]
  have hX : ∀ q, (InRange p n q ∨ InRange base size q ∨ InRange w sz q) →
      (∃ w ∈ ([] : List (Nat × Nat)), (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
        q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inr (out_frame hpre hk0 (.inl (hinP q hq)))
    · exact .inr (out_frame hpre hk0 (.inr hq))
    · exact .inr (.inl (hwin q hq).2)
  have hkp : Kept d0 d' := fun q hq => hkept q (fun hp => by rw [hinP q hp] at hq; exact absurd hq (by decide))
    (h.kp q hq)
  have hne : ∀ q, (d0.get? q).isSome → q ≠ p := fun q hq e => by
    have := hpf 0 hn; rw [BitVec.add_zero, ← e] at this; rw [this] at hq; exact absurd hq (by decide)
  have hrow : rc ≠ 0 → ∀ q, InRange rp (16 * rc.toNat) q → ¬(InRange p n q ∨ InRange base size q ∨
      InRange w sz q) := fun h0 q hq hx => by
    have hb := h.rb h0
    rcases hx with hx | hx | hx
    · have ap := hap h0
      have hrn := hb.nw
      unfold Apart at ap
      unfold NoWrap at hrn
      rw [inRange_iff hrn] at hq
      rw [inRange_iff hpn] at hx
      omega_only [ap, hq, hx]
    · exact nb_out hpre hk0 hb (.inr (.inl hx)) hq
    · exact nb_out hpre hk0 hb (.inl (by
        have := hwin q hx; rw [inRange_iff (by omega_only [g5])]; omega_only [this, g4, g0, g1])) hq
  refine ⟨ws_keep hpre h.ws hf [] hX tOffs rfl (by decide), ws_keep hpre h.wv hf [] hX [480, 1696, 1704, 1712] rfl
    (by decide), ws_cst (ws_keep hpre (cst_ws h.cst) hf [] hX cOffs rfl (by decide)),
    (h.fr.trans hf).mono fun q hq => hq.elim id fun hq => ?_, hkp,
    fun q hq => (hlive q (hne q hq)).trans (h.lv q hq), hk0, h.rcap, h.r63, fun h0 => ?_, fun a ha => ?_⟩
  · rcases hq with hq | hq | hq
    · exact .inr (.inr (hinP q hq))
    · exact .inr (.inl hq)
    · exact .inl (by have := hwin q hq; rw [inRange_iff (by omega_only [g5])]; omega_only [this, g4, g0, g1])
  · have hb := h.rb h0
    have hself : ∀ (a : BitVec 64) (k : Nat), 0 < k → InRange a k a := fun a k hk => by
      unfold InRange; rw [BitVec.sub_self]; exact hk
    have hrc : 0 < 16 * rc.toNat := by
      have : rc.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega_only [this]
    have hrp : rp ≠ p := fun e => hrow h0 rp (hself rp _ hrc) (.inl (by rw [e]; exact hself p n hn))
    exact ⟨hb.ne, hb.nw, fun i hi => hkept _ (fun hx => hrow h0 _ (in_at hb.nw hi) (.inl hx)) (hb.map i hi),
      hb.rg, hb.fresh, (hlive rp hrp).trans hb.lv⟩
  · have h0 : rc ≠ 0 := fun e => by have := h.rcap; rw [e] at this; simp at this; omega_only [ha, this]
    have hb := h.rb h0
    rw [hf.word fun j hj => by
      rw [add_off]; exact hrow h0 _ (in_at hb.nw (by have := h.rcap; omega_only [ha, hj, this]))]
    exact h.row a ha

end

end

end X86.Pilot.NC35FinFree
