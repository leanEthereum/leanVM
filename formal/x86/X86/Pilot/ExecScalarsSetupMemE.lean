module

public import X86.Pilot.ExecScalarsSetupS84
public import X86.Pilot.BumpAtEff

/-!
# `cpu::execute::execute_scalars`: the entry's empty `Mem`

`MemE` (the header as the entry writes it at frame 272: no pages, an empty links map, empty `chains`, `edges`,
`unwritten_reads`, `used` and `counts` zero), `memOf_empty` (it decodes to `MemW.empty`), `memInv_empty` (its
invariant, its blocks all empty), and `GInv.keepL` (`GInv` through a change keeping the header, the blocks' bytes and
their registry entries).
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsGSpec

@[expose] public section

/-- The `Mem`'s header as the entry writes it (the words that matter). -/
structure MemE (d : DataMem) (M : BitVec 64) : Prop where
  w0 : word d M = 0#64
  w16 : word d (at' M 16) = 0#64
  w24 : word d (at' M 24) = 0#64
  w40 : word d (at' M 40) = 0#64
  w48 : word d (at' M 48) = 0#64
  w56 : word d (at' M 56) = 0#64
  w72 : word d (at' M 72) = 0#64
  w80 : word d (at' M 80) = 0#64
  w96 : word d (at' M 96) = 0#64
  w104 : word d (at' M 104) = 0#64
  w120 : word d (at' M 120) = 0#64
  w128 : word d (at' M 128) = 0#64
  c136 : u32 d (at' M 136) = 0

theorem apartL_zero : ∀ l : List (BitVec 64 × Nat), (∀ b ∈ l, b.2 = 0) → apartL l
  | [], _ => List.Pairwise.nil
  | a :: l, h => List.Pairwise.cons (fun _ _ ha _ => absurd (h a List.mem_cons_self) ha)
      (apartL_zero l fun b hb => h b (List.mem_cons_of_mem _ hb))

section
variable {d : DataMem} {M : BitVec 64} (h : MemE d M)
include h

theorem me_len : lenAt d M = 0 := by unfold lenAt; rw [show M + BitVec.ofNat 64 16 = at' M 16 from rfl, h.w16]; rfl
theorem me_cap : capAt d M = 0 := by unfold capAt; rw [h.w0]; rfl
theorem me_mN : GPowX.mN d (at' M 24) = 0 := by
  unfold GPowX.mN; rw [show at' M 24 + BitVec.ofNat 64 16 = at' M 40 from at_add M 24 16, h.w40]; rfl
theorem me_mL : GPowX.mL d (at' M 24) = 0 := by
  unfold GPowX.mL; rw [show at' M 24 + BitVec.ofNat 64 24 = at' M 48 from at_add M 24 24, h.w48]; rfl
omit h in
theorem me_vlen {o : Nat} (ho : word d (at' M (o + 16)) = 0#64) : lenAt d (at' M o) = 0 := by
  unfold lenAt; rw [show at' M o + BitVec.ofNat 64 16 = at' M (o + 16) from at_add M o 16, ho]; rfl
omit h in
theorem me_vcap {o : Nat} (ho : word d (at' M o) = 0#64) : capAt d (at' M o) = 0 := by
  unfold capAt; rw [ho]; rfl

/-- **The empty `Mem` decodes to `MemW.empty`.** -/
theorem memOf_empty : memOf d M = MemW.empty := by
  have l0 := me_len h
  have l56 := me_vlen (o := 56) h.w72
  have l80 := me_vlen (o := 80) h.w96
  have l104 := me_vlen (o := 104) h.w120
  have hu : usedAt d M = 0 := by
    unfold usedAt; rw [show M + BitVec.ofNat 64 128 = at' M 128 from rfl, h.w128]; rfl
  have hl : mapOf d (at' M 24) = (fun _ => none, 0, 0) := by
    unfold mapOf
    rw [me_mN h, me_mL h]
    simp
  unfold memOf MemW.empty
  rw [l0, hu, h.c136, hl, l56, l80, l104]
  have hp : ∀ p : BitVec 64, pairAt d p 0 = fun _ => (0, 0) := fun p => by
    funext i
    unfold pairAt
    simp
  simp [hp, u32s]

/-- The empty `Mem`'s blocks are empty. -/
theorem me_blk : ∀ b ∈ memBlocks d M, b.2 = 0 := by
  intro b hb
  unfold memBlocks at hb
  rw [me_len h] at hb
  simp only [List.range_zero, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · show blkAt d M 24 = 0; unfold blkAt; rw [me_cap h]; rfl
  · show 24 * GPowX.mN d (at' M 24) = 0; rw [me_mN h]
  · show blkAt d (at' M 56) 8 = 0; unfold blkAt; rw [me_vcap h.w56]; rfl
  · show blkAt d (at' M 80) 8 = 0; unfold blkAt; rw [me_vcap h.w80]; rfl
  · show blkAt d (at' M 104) 4 = 0; unfold blkAt; rw [me_vcap h.w104]; rfl

end

variable [AllocModel]

theorem vecAt_zero {d : DataMem} {v : BitVec 64} {e : Nat} (hc : capAt d v = 0) (hl : lenAt d v = 0) : VecAt d v e :=
  ⟨by rw [hc, hl]; exact Nat.le_refl 0, by rw [hc, Nat.zero_mul]; decide, fun h0 => absurd hc h0⟩

/-- **The empty `Mem`'s invariant.** -/
theorem memInv_empty {d : DataMem} {M : BitVec 64} (h : MemE d M) (hM : Mapped d M 144) (hN : NoWrap M 144)
    (hG : Apart M 144 base size) : MemInv d M ∧ Put.HdrApart d M := by
  have l0 := me_len h
  have c0 := me_cap h
  have hz := me_blk h
  have hN' := hN
  unfold NoWrap at hN'
  have e24 : (at' M 24).toNat = M.toNat + 24 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨⟨vecAt_zero c0 l0, by rw [c0]; decide, by rw [l0]; decide, fun j hj => absurd hj (by rw [l0]; omega),
    fun j hj => absurd hj (by rw [l0]; omega), fun i j hi => absurd hi (by rw [l0]; omega),
    fun hc => absurd c0 hc⟩, ?_, ?_, vecAt_zero (me_vcap h.w56) (me_vlen h.w72),
    vecAt_zero (me_vcap h.w80) (me_vlen h.w96), vecAt_zero (me_vcap h.w104) (me_vlen h.w120),
    apartL_zero _ hz, fun b hb h0 => absurd (hz b hb) h0, fun hn => absurd (me_mN h) hn,
    fun b hb h0 => absurd (hz b hb) h0⟩, fun b hb h0 => absurd (hz b hb) h0⟩
  · unfold UsedOk usedAt
    rw [l0, show M + BitVec.ofNat 64 128 = at' M 128 from rfl, h.w128]
    decide
  refine ExecScalarsSetup.mapOk_empty (hM.shift (by decide)) (by unfold NoWrap; rw [e24]; omega)
    (by unfold Apart at hG ⊢; rw [e24]; omega) h.w24 ?_ ?_
  · rw [show at' M 24 + BitVec.ofNat 64 16 = at' M 40 from at_add M 24 16]; exact h.w40
  · rw [show at' M 24 + BitVec.ofNat 64 24 = at' M 48 from at_add M 24 24]; exact h.w48

/-- **`GInv` through a change** keeping the header's 96 bytes, the blocks' bytes and their registry entries. -/
theorem GInv.keepL {S : Sem} {GR : GRep S} {d d' : DataMem} {g : BitVec 64} (h : GInv GR d g)
    (h96 : ∀ i < 96, d'.get? (g + BitVec.ofNat 64 i) = d.get? (g + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ GR.blk d g, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ GR.blk d g, b.2 ≠ 0 → live d b.1 = some b.2 → live d' b.1 = some b.2) :
    GInv GR d' g ∧ GR.dec d' g = GR.dec d g ∧ GR.blk d' g = GR.blk d g := by
  obtain ⟨e1, e2, e3⟩ := GR.congr d d' g h96 hb
  refine ⟨⟨e2.mpr h.ok, e3 ▸ h.apart, fun b hb h0 => h.gh b (e3 ▸ hb) h0, fun b hb h0 => h.hdr b (e3 ▸ hb) h0,
    fun b hb h0 => hl b (e3 ▸ hb) h0 (h.live b (e3 ▸ hb) h0)⟩, e1, e3⟩

end

end X86.Pilot.ExecScalarsSetup
