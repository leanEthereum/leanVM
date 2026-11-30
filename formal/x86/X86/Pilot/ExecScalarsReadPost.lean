module

public import X86.Pilot.ExecScalarsReadPre

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect from `PostD`, first pieces

From the proved contract's `ReadOwn.PostD`: the callee-saved registers and DF (`regs_of`), data memory outside the
`Mem`'s blocks kept (`kept_of`), live blocks outside them still live (`live_of`): `MemEff`'s `kept` and `live`.
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [AllocModel] {m m' : MachineData}

/-- The callee-saved registers and DF. -/
theorem regs_of (h : ReadOwn.PostD m m') : Regs m m' := by
  obtain ⟨d, -, -, -, -, -, -, -, -, -, hsv⟩ := h.1
  exact ⟨hsv.1, hsv.2.2⟩

omit [AllocModel] in
/-- The blocks `Mem::read` may move are the `Mem`'s. -/
theorem x_inMem {q : BitVec 64} (h : ReadOwn.X m q) : InMem m.dmem (reg m .rdi) q := by
  rcases h with h | h
  · exact ⟨vblk m.dmem (reg m .rdi) 24, List.mem_append_right _ (by simp), h⟩
  · exact ⟨vblk m.dmem (at' (reg m .rdi) 104) 4, List.mem_append_right _ (by simp), h⟩

/-- **Data memory outside the `Mem`'s blocks kept.** -/
theorem kept_of (h : ReadOwn.PostD m m') : KeptOut m.dmem m'.dmem (InMem m.dmem (reg m .rdi)) := by
  obtain ⟨d, -, -, -, -, -, -, -, -, -, hsv⟩ := h.1
  exact fun q hq hs => hsv.2.1 q (fun hx => hq (x_inMem hx)) hs

/-- **Live blocks outside the `Mem`'s blocks still live.** -/
theorem live_of (h : ReadOwn.PostD m m') : ∀ q n, 0 < n → live m.dmem q = some n → Mapped m.dmem q n →
    (∀ i < n, ¬InMem m.dmem (reg m .rdi) (q + BitVec.ofNat 64 i)) → live m'.dmem q = some n := by
  obtain ⟨d, hx⟩ := h.2
  intro q n hn hl hmap hout
  have hA : ∀ i < n, ¬InArr m.dmem (ReadOwn.MOf m) (q + BitVec.ofNat 64 i) := fun i hi ha =>
    hout i hi (x_inMem (.inl ha))
  refine hx.ext.live q n hn (hx.af.gr.live q n hn hl hmap hA) (fun i hi => hx.af.gr.kept _ (hA i hi) (hmap i hi))
    fun i hi hr => hout i hi (x_inMem (.inr hr))

end

end X86.Pilot.ExecScalarsRead
