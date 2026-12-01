module

public import X86.Pilot.WitPHFree2
public import X86.Pilot.WitPHEqt

/-!
# `Witness::prove`'s head: `malloc` from a call site

`malloc(n)` by libc's contract (it returns only on success): back from it, a fresh block of `n` bytes at RAX, 16-byte
aligned, in the registry, the frame `CX m 32 0 stack` (the block was not data memory at the call), the registry at
data bytes, the caller's words and registers.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.WitPChal (G geo)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`malloc` from a call site**, by its contract. -/
theorem mlCall {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1)
    (hn0 : (reg st1.data .rdi).toNat ≠ 0) {env : Env} {i : Nat} (hpc1 : Stop.Ok env k st1 (.call "malloc" i))
    {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i) → rspOf st2.data = rspOf st1.data + 8#64 →
      SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 stack st1.data) →
      Kept st1.data.dmem st2.data.dmem →
      (∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) →
      CallFrame st.data (PB m) (svWs m) st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      reg st2.data .rax ≠ 0 → Fresh st1.data.dmem st2.data.dmem (reg st2.data .rax) (reg st1.data .rdi).toNat →
      (reg st2.data .rax).toNat % 16 = 0 →
      Adds st1.data.dmem st2.data.dmem (reg st2.data .rax) (reg st1.data .rdi).toNat →
      Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  refine CallFrame.step (hcCf hK hpre bd h) hpc1 hml (hcBase hK hpre bd h) (X := CX m 32 0 stack st1.data)
    (fun d' hq => ⟨?_, hq.1.2.2⟩) (hcWs hK hpre bd h hx) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · obtain ⟨⟨-, hok, -⟩, h0⟩ := hq
    obtain ⟨hF, -, -, hfr⟩ := hok h0
    refine hfr.mono fun q hc => ?_
    rcases hc with h' | h' | h'
    · exact .inr (.inl (fresh_none hF h'))
    · exact .inr (.inr (.inl h'))
    · unfold win at h'; rw [h.sp] at h'; exact .inr (.inr (.inr h'))
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, h16, hAd, hfr⟩ := hok h0
  refine cont st2 hpc2 hsp2 (hfr.mono fun q hc => ?_) hsv.2.1 (fun q hq1 => hAd.2 q fun he => ?_) hcf2 hcs2 h0 hF
    h16 hAd
  · rcases hc with h' | h' | h'
    · exact .inr (.inl (fresh_none hF h'))
    · exact .inr (.inr (.inl h'))
    · unfold win at h'; rw [h.sp] at h'; exact .inr (.inr (.inr h'))
  · subst he
    have := hF.2.1 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this] at hq1
    exact absurd hq1 (by decide)

end

end

end X86.Pilot.WitPHead
