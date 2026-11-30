module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round9
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round2
public import X86.Cfg.SpecWNC7Round5
public import X86.Cfg.SpecWNC7Round7
public import X86.Cfg.SpecWNC7Round8
public import X86.Cfg.SpecWNC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9
public import X86.Cfg.SpecWNC7Kit3

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Round9`

`mcpy_call` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round9

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps18 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Leaves
  X86.Pilot.NC7Round1 X86.Pilot.NC7Round2 X86.Pilot.NC7Round5 X86.Pilot.NC7Round8
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`memcpy(dst, src, n)`** from the frame: the copy's bytes, the frame's words and the callee-saved registers
kept, every other byte as it was but the red zone. -/
theorem mcpy_callW {k i : Nat} {m : MachineData} (hpre : PreR m)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {E : Env} {st : MachineState}
    {ws : List (Nat × BitVec 64)} (hws : InFrame ws) (hcf : CallFrame m (G m) ws st.data)
    (hpc : Stop.Ok E k st (.call "memcpy" i)) (hsp : rspOf st.data = G m) {dst src : BitVec 64} {n : Nat}
    (hdi : reg st.data .rdi = dst) (hsi : reg st.data .rsi = src) (hdx : reg st.data .rdx = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hdM : Mapped st.data.dmem dst n) (hdN : NoWrap dst n) (hsM : Mapped st.data.dmem src n)
    (hsN : NoWrap src n) (hds : Apart dst n src n) (hdz : Apart dst n (G m - BitVec.ofNat 64 40) 48)
    (hsz : Apart src n (G m - BitVec.ofNat 64 40) 48)
    (hdw : ∀ p ∈ ws, ∀ j < 8, ¬InRange dst n (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (hdW : ∀ q, InRange dst n q → Wt m q) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange dst n q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q) →
      Kept st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      bytesOf st'.data.dmem dst n = bytesOf st.data.dmem src n → Eventually (wstepX Alloc.Reg (Wt m)) R st') :
    Eventually (wstepX Alloc.Reg (Wt m)) R st := by
  have hP := hpre.toPre
  obtain ⟨e, hG, hr⟩ := nums hP
  have hal := hpre.al
  obtain ⟨hmZ, hnZ⟩ := zone_ok hP hcf.kept
  have hd1 : Memcpy.dst st.data = dst := hdi
  have hs1 : Memcpy.src st.data = src := hsi
  have hn1 : Memcpy.len st.data = n := by
    unfold Memcpy.len
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hz1 : Memcpy.zone st.data = G m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hsp]
  have hpreM : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact hdM
    · exact hdN
    · exact hsM
    · exact hsN
    · exact hds
    · exact hmZ
    · exact hnZ
    · exact hdz
    · exact hsz
    · rw [hsp]
      have : (rspOf m).toNat = (G m).toNat + 41712 := hr.symm
      omega
    · exact hcf.df.trans hP.df
  refine CallFrame.stepWX (env := E) hcf hpc hmc hpreM (fun q h => mcWin7 hP hdW q
      (by rw [← hd1, ← hn1, ← hz1]; exact h))
    (X := fun q => InRange (Memcpy.dst st.data) (Memcpy.len st.data) q ∨ InRange (Memcpy.zone st.data) 40 q)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs => ?_
  · intro p hp j hj h
    rw [hd1, hn1, hz1] at h
    rcases h with h | h
    · exact hdw p hp j hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact below_notIn' hP (by decide) (by have := hws p hp; omega) h
  have hfc := hq.2.2.1
  have hsv := hq.2.2.2
  have hbytes := hq.1
  rw [hd1, hn1, hz1] at hfc
  rw [hd1, hn1, hs1] at hbytes
  exact cont st2 hpc2 (by rw [hsp2, hsp]) hcf2 hfc hsv.2.1 hcs hbytes

end

end X86.Pilot.NC7Round9

end
