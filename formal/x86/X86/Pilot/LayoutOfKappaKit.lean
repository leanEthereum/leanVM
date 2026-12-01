module

public import X86.Pilot.LayoutOfIface

/-!
# `cpu::layout::layout_of`: what the steps share

The frame's geometry (`geo`), the frame as a walk's region 0 (`Fb`, 16 bytes below `F`, as the walks place it), the
read-only objects kept (`obKept`), and the body's invariant through any writes that miss the blocks, their buffers
and their headers (`Body.keep`, by `BlockAt.keep`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- Two offsets as one. -/
theorem off2 (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## A block through writes that miss it -/

/-- **A `Block` kept**: its 80 bytes and its arrays' bytes (`Y`) outside the frame `X`. -/
theorem BlockAt.keep {d0 d : DataMem} {Y Y' X : BitVec 64 → Prop} (hf : SameOutside d0 d X) {p : BitVec 64}
    {b : BlockM} (h : BlockAt d0 Y p b) (hp : ∀ i < 80, ¬X (p + BitVec.ofNat 64 i)) (hY : ∀ a, Y a → ¬X a)
    (hYY : ∀ a, Y a → Y' a) : BlockAt d Y' p b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have wk : ∀ o, o + 8 ≤ 80 → word d (p + BitVec.ofNat 64 o) = word d0 (p + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun j hj => by rw [off2]; exact hp _ (by omega)
  have w0 : word d p = word d0 p := by
    have := wk 0 (by omega)
    rwa [BitVec.add_zero] at this
  have p16 : ptrAt d (p + 16#64) = ptrAt d0 (p + 16#64) := by
    unfold ptrAt; rw [off2]; exact wk 24 (by omega)
  have l16 : lenAt d (p + 16#64) = lenAt d0 (p + 16#64) := by
    unfold lenAt; rw [off2]; rw [wk 32 (by omega)]
  have p40 : ptrAt d (p + 40#64) = ptrAt d0 (p + 40#64) := by
    unfold ptrAt; rw [off2]; exact wk 48 (by omega)
  have l40 : lenAt d (p + 40#64) = lenAt d0 (p + 40#64) := by
    unfold lenAt; rw [off2]; rw [wk 56 (by omega)]
  have hyw : ∀ a, (∀ j < 8, Y (a + BitVec.ofNat 64 j)) → word d a = word d0 a := fun a ha =>
    hf.word fun j hj => hY _ (ha j hj)
  refine ⟨w0.trans h1, fun o ho => (wk 8 (by omega)).trans (h2 o ho), l16.trans h3, fun j hj => ?_,
    fun j hj => ?_, l40.trans h6, fun j hj => ?_, fun j hj => ?_, (wk 64 (by omega)).trans h9,
    (wk 72 (by omega)).trans h10⟩
  · rw [p16]
    refine CoordAt.mono hYY (CoordAt.congr hf (fun a ha _ => hY a ha) (h4 j hj) fun i hi => ?_)
    rw [off2]
    exact hY _ (h5 _ (by omega))
  · rw [p16]; exact hYY _ (h5 j hj)
  · rw [p40, hyw _ fun i hi => by rw [off2]; exact h8 _ (by omega)]
    exact h7 j hj
  · rw [p40]; exact hYY _ (h8 j hj)

section
variable [XHostV] [AllocModel]

/-! ## The frame's geometry -/

/-- The frame as the walks' region 0: 16 bytes below RSP inside the body, 960 bytes to the return address's end. -/
def Fb (m : MachineData) : BitVec 64 := F m - 16#64

theorem geo {m : MachineData} (hpre : Pre m) :
    (W m).toNat = (rspOf m).toNat - wN ∧ (F m).toNat = (rspOf m).toNat - 936 ∧
      (Fb m).toNat = (rspOf m).toNat - 952 ∧ wN ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
      wN = stack + 4096 := by
  have h1 := hpre.sp
  have h2 := hpre.wNw
  unfold NoWrap at h2
  have hw : (W m).toNat = (rspOf m).toNat - wN := toNat_below h1
  have hF : (F m).toNat = (rspOf m).toNat - 936 := toNat_below (by unfold wN at h1; omega)
  refine ⟨hw, hF, ?_, h1, by omega, rfl⟩
  unfold Fb
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_below (by unfold wN at h1; omega), hF]
  omega

omit [XHostV] [AllocModel] in
theorem Fb_add (m : MachineData) (o : Nat) : Fb m + BitVec.ofNat 64 (o + 16) = F m + BitVec.ofNat 64 o := by
  unfold Fb
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.sub_add_cancel]

/-! ## The body through writes that miss it -/

/-- What a frame `X` must miss for the body to be kept: the bytes the blocks' contents read, the headers, the
buffers; and it lies in what the function writes. -/
def Miss (m : MachineData) (d0 : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ a, X a → ¬Yc m d0 a ∧ ¬InRange (F m + 272#64) 72 a ∧
    (∀ v ∈ vH m, capAt d0 v ≠ 0 → ¬InRange (ptrAt d0 v) (capAt d0 v * 80) a) ∧ Wr m a

omit [XHostV] [AllocModel] in
theorem vH_cases {m : MachineData} {v : BitVec 64} (hv : v ∈ vH m) :
    ∃ j < 3, v = F m + 272#64 + BitVec.ofNat 64 (24 * j) := by
  simp only [vH, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨0, by omega, by rw [Nat.mul_zero, BitVec.add_zero]⟩
  · exact ⟨1, by omega, by rw [off2]⟩
  · exact ⟨2, by omega, by rw [off2]⟩

/-- **The body kept** through a frame that misses it (`Miss`), the entry's data bytes kept, the registry's entries
at them and at the buffers kept. -/
theorem Body.keep {m : MachineData} (hpre : Pre m) {d0 d : DataMem} {n : Nat} (h : Body m d0 n)
    {X : BitVec 64 → Prop} (hf : SameOutside d0 d X) (hX : Miss m d0 X) (hkp : Kept m.dmem d)
    (hlv : ∀ q, ((m.dmem.get? q).isSome ∨ ∃ v ∈ vH m, capAt d0 v ≠ 0 ∧ q = ptrAt d0 v) → live d q = live d0 q) :
    Body m d n := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hFn : (F m + 272#64).toNat = (F m).toNat + 272 := toNat_add_ofNat _ _ (by omega)
  have hw : ∀ v ∈ vH m, ∀ o, o + 8 ≤ 24 → word d (v + BitVec.ofNat 64 o) = word d0 (v + BitVec.ofNat 64 o) := by
    intro v hv o ho
    obtain ⟨j, hj, rfl⟩ := vH_cases hv
    refine hf.word fun i hi hx => (hX _ hx).2.1 ?_
    rw [off2, off2, inRange_iff (by rw [hFn]; omega)]
    have ht := toNat_add_ofNat (F m + 272#64) (24 * j + (o + i)) (by rw [hFn]; omega)
    omega
  have hcap : ∀ v ∈ vH m, capAt d v = capAt d0 v := fun v hv => by
    have := hw v hv 0 (by omega); rw [BitVec.add_zero] at this; unfold capAt; rw [this]
  have hptr : ∀ v ∈ vH m, ptrAt d v = ptrAt d0 v := fun v hv => hw v hv 8 (by omega)
  have hlen : ∀ v ∈ vH m, lenAt d v = lenAt d0 v := fun v hv => by unfold lenAt; rw [hw v hv 16 (by omega)]
  have hY : ∀ a, Yc m d0 a → ¬X a := fun a ha hx => (hX a hx).1 ha
  have hYY : ∀ a, Yc m d0 a → Yc m d a := fun a ⟨y1, y2, y3, y4⟩ =>
    ⟨y1, by rw [hf a (hY a ⟨y1, y2, y3, y4⟩)]; exact y2, y3, fun v hv => by
      rw [hcap v hv, hptr v hv]; exact y4 v hv⟩
  have hbl : ∀ v ∈ vH m, ∀ {bs : List BlockM}, BlocksAt d0 (Yc m d0) v bs → BlocksAt d (Yc m d) v bs := by
    intro v hv bs ⟨hl, hb⟩
    refine ⟨(hlen v hv).trans hl, fun i hi => ?_⟩
    rw [hptr v hv]
    refine BlockAt.keep hf (hb i hi) (fun j hj hx => ?_) hY hYY
    have hbo := h.buf v hv
    obtain ⟨b1, -, -, b4⟩ := hbo
    have hc0 : capAt d0 v ≠ 0 := fun e => by rw [← hl] at hi; omega
    obtain ⟨-, -, -, hnw, -, -⟩ := b4 hc0
    unfold NoWrap at hnw
    refine (hX _ hx).2.2.1 v hv hc0 ?_
    rw [off2, inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨hbl _ (by simp [vH]) h.push, hbl _ (by simp [vH]) h.pull, hbl _ (by simp [vH]) h.count,
    fun v hv => ?_, fun v hv v' hv' hne hc hc' => ?_, (h.fr.trans hf).mono fun a ha => ha.elim id
      fun hx => (hX a hx).2.2.2, hkp, fun q hq => (hlv q (.inl hq)).trans (h.lv q hq)⟩
  · obtain ⟨b1, b2, b3, b4⟩ := h.buf v hv
    unfold BufOk
    rw [hcap v hv, hlen v hv, hptr v hv]
    refine ⟨b1, b2, b3, fun hc0 => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := b4 hc0
    refine ⟨c1, (hlv _ (.inr ⟨v, hv, hc0, rfl⟩)).trans c2, fun i hi => ?_, c4, c5, c6⟩
    have hnw := c4
    unfold NoWrap at hnw
    rw [hf _ fun hx => (hX _ hx).2.2.1 v hv hc0 (by rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]; omega)]
    exact c3 i hi
  · rw [hcap v hv, hptr v hv, hcap v' hv', hptr v' hv'] at *
    exact h.ap v hv v' hv' hne hc hc'

end

end

end X86.Pilot.LayoutOf
