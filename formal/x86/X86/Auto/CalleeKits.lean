module

public import X86.Auto.KeepFr
public import X86.Auto.FindFirstDefs

/-!
# Callees' posts from a frame (effect and result in one lemma)

A callee called with RSP at `b + o` (`b` the caller's frame base) writes frame pieces: `memcpyPostFr`,
`findFirstPostFr`, `firstNoncePostFr` state its effect as `FrP b L` (the form `FrLocal.eff`, `At2H.footFr` and a
caller's "written only in" fact take) with its result. Registers as `reg d r` or `d.regs.get64 r` alike (`reg` is
reducible): pass `auto_args`' hypotheses as they are.
-/

namespace X86.Auto.V

open X86 X86.Pilot

@[expose] public section

variable {d d' : MachineData} {b : BitVec 64} {o : Nat}

/-- **`memcpy` into the frame** (destination `b + od`, `n` bytes, RSP at `b + o`): the destination and the red zone
written, the bytes copied. -/
theorem memcpyPostFr {od n : Nat} (hdi : reg d .rdi = b + BitVec.ofNat 64 od) (hn : (reg d .rdx).toNat = n)
    (hsp : rspOf d = b + BitVec.ofNat 64 o) (ho : 40 ≤ o) (hq : Memcpy.Post d d') :
    SameOutside d.dmem d'.dmem (FrP b [(od, n), (o - 40, 40)]) ∧
      bytesOf d'.dmem (b + BitVec.ofNat 64 od) n = bytesOf d.dmem (Memcpy.src d) n ∧ Saved d d' := by
  obtain ⟨hby, -, hf, hs⟩ := hq
  have hd : Memcpy.dst d = b + BitVec.ofNat 64 od := hdi
  have hl : Memcpy.len d = n := hn
  have hz : Memcpy.zone d = b + BitVec.ofNat 64 (o - 40) := by unfold Memcpy.zone; rw [hsp, sub_off _ ho]
  rw [hd, hl] at hby hf
  rw [hz] at hf
  exact ⟨hf.mono fun a h => h.elim (fun h => ⟨_, List.mem_cons_self, h⟩)
    fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩, hby, hs⟩

/-- `memcpy`'s red zone with RSP at `b + o`. -/
theorem memcpyZone (hsp : rspOf d = b + BitVec.ofNat 64 o) (ho : 40 ≤ o) :
    Memcpy.zone d = b + BitVec.ofNat 64 (o - 40) := by
  unfold Memcpy.zone; rw [hsp, sub_off _ ho]

/-- **`first_nonce` from the frame** (RSP at `b + o`): its stack written. -/
theorem firstNoncePostFr (hsp : rspOf d = b + BitVec.ofNat 64 o) (ho : 2832 ≤ o) (hq : FirstNonce.Post d d') :
    SameOutside d.dmem d'.dmem (FrP b [(o - 2832, 2832)]) ∧ Saved d d' :=
  ⟨hq.2.1.mono fun _ h => ⟨_, List.mem_singleton_self _, by
    unfold FirstNonce.TOf at h; rwa [hsp, sub_off _ ho] at h⟩, hq.2.2⟩

/-- **`find_first` from the frame** (RSP at `b + o`): its stack written, its result. -/
theorem findFirstPostFr [XHostV] [X86.AllocModel] (hsp : rspOf d = b + BitVec.ofNat 64 o) (ho : 2928 ≤ o)
    (hq : Auto.FindFirst.PostV d d') :
    SameOutside d.dmem d'.dmem (FrP b [(o - 2928, 2928)]) ∧ Saved d d' ∧
      FoldReduce.Enc (Auto.FindFirst.res d) (reg d' .rax) (reg d' .rdx) := by
  have hW : Auto.FindFirst.W d = b + BitVec.ofNat 64 (o - 2928) := by
    unfold Auto.FindFirst.W; rw [hsp, sub_off _ ho]
  exact ⟨hq.1.same.mono fun a ⟨c, hc, h⟩ => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton.mp hc, hW] at h; exact h⟩, hq.1.saved, hq.2⟩

end

end X86.Auto.V
