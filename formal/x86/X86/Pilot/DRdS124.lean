module

public import X86.Pilot.DRdCuts
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round_58de4d22
public meta import X86.Sym

/-!
# `round`: `absorb(g_inf)` (124 to 129)

`ab_step`: `absorb(x)` from a call leaf 8 above the frame, in the first phase: the state observes `x`, the frame and
the first phase kept. `s124`: the walk from 124 to the call, then `ab_step`.
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round_58de4d22

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- **`absorb(x)`** from a call leaf 8 above the frame. -/
theorem ab_step {kk i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} (hpre : Pre K m)
    (hcl : Calls) (hpc : Stop.Ok env kk st (.call X86.Code.F.Absorb_b294ecf2.sym i))
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 8) (hdi : reg st.data .rdi = selfOf m)
    (hcf : CallFrame m (B m) (ws m) st.data) (hP : P1 K m st.data.dmem) (hg : word st.data.dmem (selfOf m) = 0)
    {f : Fs} (hf : fsOf st.data.dmem (selfOf m) = f) (hn : f.pend.toNat ≤ 4) {x : V}
    (h0 : reg st.data .rsi = ADModel.lo x) (h1 : reg st.data .rdx = ADModel.hi x) (h2 : reg st.data .rcx = 1)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (kk + i) → rspOf st2.data = B m + BitVec.ofNat 64 16 →
      CallFrame m (B m) (ws m) st2.data → P1 K m st2.data.dmem → fsOf st2.data.dmem (selfOf m) = obs f x →
      word st2.data.dmem (selfOf m) = 0 →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) → Eventually stepX R st2) :
    Eventually stepX R st := by
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hn' : (word st.data.dmem (selfOf m + BitVec.ofNat 64 224)).toNat ≤ 4 := by rw [← hf] at hn; exact hn
  have hPa := ab_pre hpre hsp hdi hcf.kept hP hg hn'
  refine call_leaf hpc hcl.ab hPa fun st2 hpc2 hsp2 hq => ?_
  have hsv := hq.2.2.2
  have hfr := hq.2.2.1
  have hXa : ∀ q, (InRange (FsAbsorb.selfOf st.data + BitVec.ofNat 64 24) 208 q ∨
      InRange (FsAbsorb.F st.data) 336 q) →
      InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32) :=
    fun q h => ab_frame hpre hsp hdi h
  have hfs := ADAbsorb.absorb_fs hPa hq
  have hS : FsAbsorb.selfOf st.data = selfOf m := hdi
  rw [hS, hf] at hfs
  have hF : (FsAbsorb.F st.data).toNat = (B m).toNat + 8 - 336 := by
    unfold FsAbsorb.F
    rw [toNat_below (by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega), hsp, toNat_add_ofNat _ _ (by omega)]
  refine cont st2 hpc2 (by rw [hsp2, hsp, ← add_ofNat_add]) (hcf.call hsv hfr (p1_words hpre hXa))
    (p1_step hpre hP hfr hXa) ?_ ?_ hsv.1
  · rw [hfs, obs]
    have e0 : FsAbsorb.c0Of st.data = _ := h0
    have e1 : FsAbsorb.c1Of st.data = _ := h1
    have e2 : FsAbsorb.tagOf st.data = 1 := h2
    rw [e0, e1, e2]
  · rw [keepW hfr (by omega) fun q h => by
      rcases h with h | h
      · rw [hS, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
          at h
        omega
      · rw [inRange_iff (by omega), hF] at h; omega]
    exact hg

end

end

end X86.Pilot.DRd
