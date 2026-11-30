module

public import X86.Pilot.MsoEntry

/-!
# `multilinear::stack_offsets`: what `Fix` gives and keeps

`notBlk`: a byte data memory at the entry is not the block's. `Fix.mem`: `Fix` through writes in the block alone.
`szKept`: the sizes as at the entry. `fixMap`: the frame, `out` and the sizes data memory.
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ZeroedKit

@[expose] public section

variable [AllocModel]

theorem notBlk {m : MachineData} {q : BitVec 64} {d : DataMem} (hb : BlkOk m q d) {a : BitVec 64}
    (ha : (m.dmem.get? a).isSome) : ¬InRange q (8 * nOf m) a := by
  intro hx
  by_cases h0 : nOf m = 0
  · rw [h0] at hx; unfold InRange at hx; omega
  · exact RustAlloc.not_fresh (hb.2 h0).2.2.1 ha hx

/-- **`Fix` through writes in the block**. -/
theorem Fix.mem {m : MachineData} (h : Pre m) {q : BitVec 64} {d d' : MachineData} (hx : Fix m q d)
    (hf : SameOutside d.dmem d'.dmem (InRange q (8 * nOf m))) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hsp : rspOf d' = rspOf d) (hbx : reg d' .rbx = reg d .rbx) (h14 : reg d' .r14 = reg d .r14)
    (hcs : ∀ r ∈ [Reg64.rbp, .r13], reg d' r = reg d r) : Fix m q d' := by
  obtain ⟨hFm, hFn⟩ := frameMap h
  have b0 := base_nw (self := ‹AllocModel›)
  have hfr : ∀ o, o + 8 ≤ 72 → ∀ i < 8, ¬InRange q (8 * nOf m) (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by
      rw [← add_ofNat_add]
      exact notBlk hx.blk (hFm _ (by omega))
  have hl : ∀ a, live d'.dmem a = live d.dmem a := live_eq hf fun i hi hx' => by
    by_cases h0 : nOf m = 0
    · rw [h0] at hx'; unfold InRange at hx'; omega
    · exact not_inRange_of_apart (hx.blk.2 h0).2.2.1.2.2.2.symm b0 (hx.blk.2 h0).2.2.1.1 hi hx'
  refine ⟨hsp.trans hx.rsp, hbx.trans hx.rbx, h14.trans hx.r14, fun r hr => (hcs r hr).trans (hx.cs r hr),
    hx.cf.keep hf (fun p hp i hi => hfr p.1 (by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp) i hi) hdf hk, (hf.word (hfr 8 (by decide))).trans hx.w8,
    (hf.word (hfr 16 (by decide))).trans hx.w16, (hf.word (hfr 24 (by decide))).trans hx.w24,
    ⟨hx.blk.1, fun h0 => ?_⟩, (hx.frame.trans hf).mono fun a ha => ha.elim id .inl⟩
  · obtain ⟨q0, qa, hF, hadd⟩ := hx.blk.2 h0
    exact ⟨q0, qa, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
      ⟨(hl q).trans hadd.1, fun a ha => (hl a).trans (hadd.2 a ha), hadd.3⟩⟩

/-- **The sizes** as at the entry. -/
theorem szKept {m : MachineData} (h : Pre m) {q : BitVec 64} {d : MachineData} (hx : Fix m q d) {t : Nat}
    (ht : t < nOf m) : word d.dmem (szP m + BitVec.ofNat 64 (8 * t)) = sOf m t := by
  have h0 : nOf m ≠ 0 := by omega
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  have sN := h.sNw
  have sW := h.sW h0
  have sZ := h.sZ h0
  have sG := h.sG h0
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW sZ sG
  refine hx.frame.word fun i hi hc => ?_
  rcases hc with hc | hc | hc | hc
  · rw [← add_ofNat_add] at hc
    exact notBlk hx.blk (h.sMap _ (by omega)) hc
  · revert hc; range_omega
  · revert hc; range_omega
  · revert hc; range_omega

/-- The frame, `out` and the sizes data memory at a later point. -/
theorem fixMap {m : MachineData} (h : Pre m) {q : BitVec 64} {d : MachineData} (hx : Fix m q d) :
    Mapped d.dmem (F m) 72 ∧ Mapped d.dmem (outOf m) 32 ∧ Mapped d.dmem (szP m) (8 * nOf m) :=
  ⟨(frameMap h).1.of_kept hx.cf.kept, h.oMap.of_kept hx.cf.kept, h.sMap.of_kept hx.cf.kept⟩

end

end X86.Pilot.Mso
