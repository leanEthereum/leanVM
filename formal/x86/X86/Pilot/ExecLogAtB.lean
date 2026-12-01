module

public import X86.Pilot.ExecLogAtFin

/-!
# `cpu::execute::log_at`: from `k_word_at`'s return

`tailB`: `k_word_at`'s `Err` written into the result and returned, or its word passed to `log_below` (`Call`) and on
to `tailC`; `log_below` keeps the frame, the result and the window's bottom, which miss the `GPow`'s blocks.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX
open X86.Pilot.ExecDlogAt (cD loD hiD BoxD G)

@[expose] public section

def lbL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow9log_below"

theorem away_sub {d : DataMem} {s V V' : BitVec 64} {n n' : Nat} (h : Away d s V n) (h1 : V.toNat ≤ V'.toNat)
    (h2 : V'.toNat + n' ≤ V.toNat + n) : Away d s V' n' :=
  ⟨ExecDlogAt.apart_in h.hs h1 h2, ExecDlogAt.apart_in h.hp h1 h2, fun hn => ExecDlogAt.apart_in (h.hi hn) h1 h2,
    fun hn => ExecDlogAt.apart_in (h.hc hn) h1 h2⟩

section
variable [XHostV] [AllocModel]

/-- **Through `log_below`** from its call `d`: a range apart from the `GPow`'s blocks, data memory, stays so; one also
apart from its box word, the registry and `log_below`'s window keeps its bytes. -/
theorem lb_keep {m d d' : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m) (hdi : reg d .rdi = gOf m)
    (hf : SameOutside m.dmem d.dmem (InRange (W 536 m) (stack + 536))) (hk : Kept m.dmem d.dmem)
    (hP : LogBelow.Pre d) (hq : LogBelow.Post d d') {a : BitVec 64} {n : Nat} (haw : Away m.dmem (gOf m) a n)
    (ha : NoWrap a n) (hm : Mapped d.dmem a n) :
    Mapped d'.dmem a n ∧ (Apart a n (W 536 m) (stack + 424) → Apart a n base size →
      Apart a n (gOf m + BitVec.ofNat 64 88) 8 →
      ∀ i < n, d'.dmem.get? (a + BitVec.ofNat 64 i) = d.dmem.get? (a + BitVec.ofNat 64 i)) := by
  obtain ⟨-, -, hmp, -, -⟩ := hq
  have gl := hmp.gl
  have hself : selfOf d = gOf m := hdi
  have gp := hP.gp
  rw [hself] at gp gl
  rw [wl_eq hpre hsp] at gl
  have aw := away_tr hpre hf hk haw
  have n88 : NoWrap (gOf m + BitVec.ofNat 64 88) 8 := hpre.sNw.shift (by omega_only []) (by omega_only [])
  have wn : NoWrap (W 536 m) (stack + 424) := hpre.wNw.mono (by omega_only [])
  refine ⟨fun i hi => gl.mp _ (notFr gp aw ha hi) (hm i hi), fun hW hG h88 i hi => gl.so _ fun h => ?_⟩
  rcases h with h | h
  · exact notChg gp aw ha hW wn hG hm hi h
  · exact not_inRange_of_apart h88 ha n88 hi h

end

end

end X86.Pilot.ExecLogAt
