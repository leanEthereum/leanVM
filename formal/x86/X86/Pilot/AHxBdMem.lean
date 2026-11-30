module

public import X86.Pilot.AHxMemFor
public import X86.Pilot.PutEff

/-!
# The `Mem` through a callee that changes the window and a set apart from the `Mem`

`MemAt.chg`: a callee (as `dlog_at`, which writes the `GPow`'s box word) that changes memory only in the window, a
set `G` missing the `Mem`'s header and blocks, the registry and bytes that were not data memory, keeping data memory
and its registry entries, leaves `MemAt` at `withMem m d` (the entry's registers, the new memory), the model's `Mem`,
and a `MemEff` writing in the window and `G`.
-/

namespace X86.Pilot.AHxBd

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.PBits (MemAt WinN)

@[expose] public section

/-- The machine `m` with memory `d`. -/
def withMem (m : MachineData) (d : DataMem) : MachineData := { m with dmem := d }

variable [AllocModel]

/-- A registry byte or a byte that was not data memory is not a `Mem` byte. -/
theorem notMem_reg {d : DataMem} {M q : BitVec 64} (hi : MemInv d M) (h : InRange base size q ∨ d.get? q = none) :
    ¬InMem d M q := fun ⟨b, hb, hq⟩ => by
  have h0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hq; omega
  obtain ⟨hm, hn⟩ := hi.own b hb h0
  obtain ⟨-, e⟩ := inRange_eq hq
  rcases h with h | h
  · have hg := hi.gh b hb h0
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0 hn
    unfold Apart at hg
    have hq' := hq
    unfold InRange at hq'
    rw [← e] at h
    rw [X86.Sym.inRange_iff b0, X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
    omega
  · have := hm _ hq
    rw [e, h] at this
    exact absurd this (by decide)

/-- **The `Mem` through such a callee**, its blocks kept too. -/
theorem MemAt.chgB {n : Nat} {m : MachineData} {M : BitVec 64} (h : MemAt n m M) {d : DataMem}
    {G : BitVec 64 → Prop} (hG : ∀ q, G q → ¬InRange M 144 q ∧ ¬InMem m.dmem M q)
    (hf : SameOutside m.dmem d (fun q => WinN n m q ∨ G q ∨ InRange base size q ∨ m.dmem.get? q = none))
    (hl : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q) (hk : Kept m.dmem d) :
    MemAt n (withMem m d) M ∧ memOf d M = memOf m.dmem M ∧
      MemEff m.dmem d M (fun q => WinN n m q ∨ G q) (memOf m.dmem M) ∧ memBlocks d M = memBlocks m.dmem M := by
  have hY : ∀ q, (WinN n m q ∨ G q ∨ InRange base size q ∨ m.dmem.get? q = none) →
      ¬InRange M 144 q ∧ ¬InMem m.dmem M q := fun q hq => by
    rcases hq with hq | hq | hq
    · refine ⟨fun hh => ?_, h.notMemQ hq⟩
      obtain ⟨i, hi, e⟩ : ∃ i, i < 144 ∧ q = M + BitVec.ofNat 64 i :=
        ⟨_, (inRange_eq hh).1, (inRange_eq hh).2.symm⟩
      subst e
      unfold WinN at hq
      exact not_inRange_of_apart h.hW h.hNw h.stk.wNw hi hq
    · exact hG q hq
    · refine ⟨fun hh => ?_, notMem_reg h.inv hq⟩
      rcases hq with hq | hq
      · obtain ⟨i, hi, e⟩ : ∃ i, i < 144 ∧ q = M + BitVec.ofNat 64 i :=
          ⟨_, (inRange_eq hh).1, (inRange_eq hh).2.symm⟩
        subst e
        exact not_inRange_of_apart h.hG h.hNw base_nw hi hq
      · have := h.hMap _ (inRange_eq hh).1
        rw [(inRange_eq hh).2, hq] at this
        exact absurd this (by decide)
  have hlb : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → live d b.1 = live m.dmem b.1 := fun b hb h0 =>
    hl _ ((h.inv.own b hb h0).1 0 (by omega) |> fun h => by rwa [BitVec.add_zero] at h)
  have hkb : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Mapped d b.1 b.2 := fun b hb h0 =>
    (h.inv.own b hb h0).1.of_kept hk
  have hwm : Mapped d (W n m) (stack + n + 8) := h.stk.wMap.of_kept hk
  obtain ⟨hA, hO⟩ := AHx.MemAt.foreign h (d := withMem m d) rfl rfl hf hY hlb hkb hwm (h.hMap.of_kept hk)
  obtain ⟨hi, eB, -⟩ := Put.inv_reg h.inv h.hNw hf hY hlb hkb
  refine ⟨hA, hO, ⟨hO, hi, hf.mono fun q hq => ?_, fun b hb i hi' => ?_, fun q k hk0 hlq hmq _ => ?_,
    KeptOut.of_kept hk _⟩, eB⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inr (.inr (.inl (.inl hq)))
    · exact .inr (.inr (.inl (.inr hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inr (.inr (.inr (.inl hq)))
  · rw [eB] at hb
    exact .inl (Put.inMem_of h.inv hb hi')
  · have := hl q (by have := hmq 0 hk0; rwa [BitVec.add_zero] at this)
    rw [this, hlq]

/-- **The `Mem` through such a callee**: see the module doc. -/
theorem MemAt.chg {n : Nat} {m : MachineData} {M : BitVec 64} (h : MemAt n m M) {d : DataMem}
    {G : BitVec 64 → Prop} (hG : ∀ q, G q → ¬InRange M 144 q ∧ ¬InMem m.dmem M q)
    (hf : SameOutside m.dmem d (fun q => WinN n m q ∨ G q ∨ InRange base size q ∨ m.dmem.get? q = none))
    (hl : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q) (hk : Kept m.dmem d) :
    MemAt n (withMem m d) M ∧ memOf d M = memOf m.dmem M ∧
      MemEff m.dmem d M (fun q => WinN n m q ∨ G q) (memOf m.dmem M) :=
  let h' := MemAt.chgB h hG hf hl hk
  ⟨h'.1, h'.2.1, h'.2.2.1⟩

end

end X86.Pilot.AHxBd
