module

public import X86.Pilot.SweepFCCuts
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: the entry

`w0`: the pushes, the spills, the empty vector `{ cap: 0, ptr: 8, len: 0 }` in the frame, to the bus loop's head
(`At31` at claim 0) or, with no bus claim, the tables' (`At50` at table 0). `mem_walk`: `Mem` through writes in the
frame outside the header.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

/-- A zero test `x & x = 0`. -/
theorem tz [Labels] {E : Env} {x : Sym} {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = b) :
    b = true ↔ x.eval E = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

/-- `x - 176 + (176 + o)` is `x + o`. -/
theorem sub_add_off (x : BitVec 64) (o : Nat) :
    x - BitVec.ofNat 64 176 + BitVec.ofNat 64 (176 + o) = x + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, below_add]

variable [AllocModel] [XHostV]

/-- **`Mem` through writes in the frame outside the header.** -/
theorem mem_walk {m0 : MachineData} (hpre : Pre m0) {ps : List (CE × BitVec 64)} {d d' : DataMem}
    (hM : Mem m0 ps d) (hk : Kept d d') {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → (B m0).toNat ≤ a.toNat ∧ a.toNat < (B m0).toNat + 176 ∧
      (a.toNat < (B m0).toNat + 24 ∨ (B m0).toNat + 48 ≤ a.toNat)) : Mem m0 ps d' := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have fN' := fN
  unfold NoWrap at fN'
  have fG' := fG
  unfold Apart at fG'
  have hb0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb0
  -- a byte `X` holds is the entry's data memory, not in the registry
  have hXm : ∀ a, X a → (m0.dmem.get? a).isSome := fun a ha => by
    obtain ⟨h1, h2, -⟩ := hX a ha
    have e : a = B m0 + BitVec.ofNat 64 (a.toNat - (B m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e]
    exact fM _ (by omega)
  have hXg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hx => by
    obtain ⟨h1, h2, -⟩ := hX _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  have hlv := MallocKit.live_eq hf hXg
  have hhv : ∀ o, o + 8 ≤ 24 → word d' (hv m0 + BitVec.ofNat 64 o) = word d (hv m0 + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi hx => by
      obtain ⟨h1, h2, h3⟩ := hX _ hx
      have ehv : (hv m0).toNat = (B m0).toNat + 24 := toNat_add_ofNat _ _ (by omega)
      have e1 : (hv m0 + BitVec.ofNat 64 o).toNat = (B m0).toNat + 24 + o := by
        rw [toNat_add_ofNat _ _ (by omega), ehv]
      have e : (hv m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m0).toNat + 24 + o + i := by
        rw [toNat_add_ofNat _ _ (by omega), e1]
      rw [e] at h1 h2 h3
      omega
  have hc : word d' (hv m0) = word d (hv m0) := by
    have := hhv 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hcap : capAt d' (hv m0) = capAt d (hv m0) := by unfold capAt; rw [hc]
  have hptr : ptrAt d' (hv m0) = ptrAt d (hv m0) := hhv 8 (by decide)
  have hlen : lenAt d' (hv m0) = lenAt d (hv m0) := by unfold lenAt; rw [hhv 16 (by decide)]
  -- bytes that are not the entry's data memory are kept
  have hnx : ∀ a, m0.dmem.get? a = none → ¬X a := fun a h0 hx => by
    have := hXm a hx
    rw [h0] at this
    exact absurd this (by decide)
  obtain ⟨⟨hvec, hl, hxs, hblk, hcps, hpw⟩, hfr, hlv0⟩ := hM
  refine ⟨⟨hvec.keep hc hptr hlen hlv hk, by rw [hlen]; exact hl, ?_, by rw [hcap, hptr]; exact hblk, ?_, hpw⟩,
    fun a ha => by
      rw [hf a fun hx => ha (.inl ?_)]
      · exact hfr a ha
      · obtain ⟨h1, h2, -⟩ := hX a hx
        rw [inRange_iff (by omega_only [w0])]
        omega_only [h1, h2, hB, hW, h0],
    fun a h8 ha => by rw [hlv]; exact hlv0 a h8 ha⟩
  · rw [hptr]
    have hc0 := hvec.own
    by_cases hz : capAt d (hv m0) = 0
    · have : ps.length = 0 := by have := hvec.le; omega
      rw [this] at hxs ⊢
      exact hxs
    · obtain ⟨-, -, oM, oN, -, -⟩ := hc0 hz
      have hl' := hvec.le
      rw [← hxs]
      unfold elems elem
      refine List.map_congr_left fun j hj => List.map_congr_left fun i hi => hf.word fun i' hi' => hnx _ ?_
      have hj' := List.mem_range.mp hj
      have hi'' := List.mem_range.mp hi
      have hb := PushKit.bound (w := 4) hj' hi'' hi'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hblk hz _ (by omega)
  · intro c hc'
    obtain ⟨hz, hnz⟩ := hcps c hc'
    refine ⟨hz, fun hn => ?_⟩
    obtain ⟨f0, fM', fN', fG', fL, fA, fB, fP⟩ := hnz hn
    refine ⟨f0, fM'.of_kept hk, fN', fG', by rw [hlv]; exact fL, fA, ?_, by rw [hcap, hptr]; exact fP⟩
    rw [hf.bytesOf fun i hi => hnx _ (f0 i hi)]
    exact fB

end

end X86.Pilot.SweepFC
