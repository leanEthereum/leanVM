module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round2
public import X86.Cfg.SpecWNC7Round1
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

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Round2`

`mset_call` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps17
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Facts3 X86.Pilot.NC7Round1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`memset(G + o, 0, n)`** from the frame: the range zero, the frame's words and the callee-saved registers kept,
every other byte as it was but the red zone. -/
theorem mset_callW {k i : Nat} {m : MachineData} (hpre : PreR m)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) {E : Env} {st : MachineState}
    {ws : List (Nat × BitVec 64)} (hws : InFrame ws) (hcf : CallFrame m (G m) ws st.data)
    (hpc : Stop.Ok E k st (.call "memset" i)) (hsp : rspOf st.data = G m) {o n : Nat}
    (hdi : reg st.data .rdi = G m + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = 0)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 n) (h8 : 8 ≤ o) (hon : o + n ≤ 41712)
    (hw : wsOff ws o (o + n) = true) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 8 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem
        (fun q => InRange (G m + BitVec.ofNat 64 o) n q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q) →
      Kept st.data.dmem st'.data.dmem → st'.data.df = st.data.df →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ j, j + 8 ≤ n → word st'.data.dmem (G m + BitVec.ofNat 64 (o + j)) = 0) →
      Eventually (wstepX Alloc.Reg (Wt m)) R st') :
    Eventually (wstepX Alloc.Reg (Wt m)) R st := by
  have hP := hpre.toPre
  obtain ⟨e, hG, hr⟩ := nums hP
  have hal := hpre.al
  have hw96 : 96 ≤ WIN := by unfold WIN; omega
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  obtain ⟨hmZ, hnZ⟩ := zone_ok hP hcf.kept
  have hb : (G m - BitVec.ofNat 64 40).toNat = (G m).toNat - 40 := toNat_below (by omega)
  have hd1 : Memset.dst st.data = G m + BitVec.ofNat 64 o := hdi
  have hn1 : Memset.len st.data = n := by
    unfold Memset.len
    rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb1 : Memset.byte st.data = 0 := by unfold Memset.byte; rw [hsi]; rfl
  have hz1 : Memset.zone st.data = G m - BitVec.ofNat 64 40 := by unfold Memset.zone; rw [hsp]
  have hmO : Mapped st.data.dmem (G m + BitVec.ofNat 64 o) n := hmG.shift (by omega)
  have hpreM : Memset.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hn1, hz1]
    · exact hmO
    · unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · exact hmZ
    · exact hnZ
    · unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), hb]
      omega
    · rw [hsp]
      have : (rspOf m).toNat = (G m).toNat + 41712 := hr.symm
      omega
    · exact hcf.df.trans hP.df
  refine CallFrame.stepWX (env := E) hcf hpc hms hpreM (fun q h => frWin7 hP hon q
      (by rw [← hd1, ← hn1, ← hz1]; exact h))
    (X := fun q => InRange (Memset.dst st.data) (Memset.len st.data) q ∨ InRange (Memset.zone st.data) 40 q)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs => ?_
  · intro p hp j hj h
    rw [hd1, hn1, hz1] at h
    rcases h with h | h
    · exact ws_off hP hw (o := o) (n := n) (Nat.le_refl _) (Nat.le_refl _) (by omega) p hp j hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact below_notIn' hP (by decide) (by have := hws p hp; omega) h
  have hfc := hq.2.2.1
  have hsv := hq.2.2.2
  have hbytes := hq.1
  rw [hd1, hn1, hz1] at hfc
  rw [hd1, hn1, hb1] at hbytes
  refine cont st2 hpc2 (by rw [hsp2, hsp]) hcf2 hfc hsv.2.1 hsv.2.2 hcs fun j hj => ?_
  rw [add_ofNat_add]
  exact word_zero_of hbytes (hmO.of_kept hsv.2.1) hj

end

end X86.Pilot.NC7Round2

end
