module

public import X86.Pilot.PBitsMem
public import X86.Pilot.PutReg

/-!
# The `Mem`'s facts through a foreign callee

`MemAt.foreign`: a callee that does not own the `Mem` (`log_at`, `dlog_at`, `GPow`'s methods, `word_at`) and changes
memory only in `Y`, missing the `Mem`'s header and blocks, keeping its blocks data memory with their registry entries,
leaves `MemAt` at a machine with the same RSP and DF (its window and header still data memory), and the model's `Mem`.
A `GPow` callee frees and allocates its own blocks, so a `MemEff` from the entry across it cannot hold (`MemEff.live`);
callers compose `MemEff`s from the machine after it.
-/

namespace X86.Pilot.AHx

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.PBits (MemAt WinN)

@[expose] public section

variable [AllocModel]

/-- **`MemAt` through a foreign callee**: see the module doc. -/
theorem MemAt.foreign {n : Nat} {m : MachineData} {M : BitVec 64} (h : MemAt n m M) {d : MachineData}
    (hrsp : rspOf d = rspOf m) (hdf : d.df = m.df) {Y : BitVec 64 → Prop} (hf : SameOutside m.dmem d.dmem Y)
    (hY : ∀ q, Y q → ¬InRange M 144 q ∧ ¬InMem m.dmem M q)
    (hl : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → live d.dmem b.1 = live m.dmem b.1)
    (hk : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Mapped d.dmem b.1 b.2)
    (hw : Mapped d.dmem (W n m) (stack + n + 8)) (hh : Mapped d.dmem M 144) :
    MemAt n d M ∧ memOf d.dmem M = memOf m.dmem M := by
  obtain ⟨hi, eB, eO⟩ := Put.inv_reg h.inv h.hNw hf hY hl hk
  have eW : W n d = W n m := by unfold W; rw [hrsp]
  have hs := h.stk
  refine ⟨⟨⟨by rw [hrsp]; exact hs.sp, by rw [eW]; exact hw, by rw [eW]; exact hs.wNw, by rw [eW]; exact hs.wG,
      by rw [hdf]; exact hs.df⟩, hi, hh, h.hNw, by rw [eW]; exact h.hW, h.hG, fun b hb h0 => ?_, fun b hb h0 => ?_,
      by rw [hrsp]; exact h.al⟩, eO⟩
  · rw [eB] at hb
    rw [eW]
    exact h.win b hb h0
  · rw [eB] at hb
    exact h.hdr b hb h0

end

end X86.Pilot.AHx
