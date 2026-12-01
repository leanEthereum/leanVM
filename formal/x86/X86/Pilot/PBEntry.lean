module

public import X86.Pilot.PBFrame

/-!
# `coverage::Region::plan`: the entry, through `sorted_firsts(raw)`

`entry`: the pushes and the arguments' spills (`out` at 232, `children` at 24), then `sorted_firsts(raw)` into the
frame's 24 bytes at 240 (`raw_order`), to directive 19 (`A19`). `sfPre`: `sorted_firsts`' precondition at any call
from the frame's base, its `out` in the frame, its claims read only or not data memory at the entry.
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.PBWalks X86.Code.F.Plan_44ada0a6

@[expose] public section

def sfL : Label := "_RNvNtCs8SLQQgvuA4H_11aggregation8coverage13sorted_firsts"

section
variable [AllocModel]

/-- **Back from `sorted_firsts(raw)`.** -/
structure A19 [XHostV] (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  out : word st.data.dmem (B m + BitVec.ofNat 64 232) = outOf m
  chp : word st.data.dmem (B m + BitVec.ofNat 64 24) = chP m
  rbp : reg st.data .rbp = rawP m
  r12 : reg st.data .r12 = reg m .rsi
  r13 : reg st.data .r13 = reg m .rcx
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = B m + BitVec.ofNat 64 240
  mem : Mem m st.data
  ro : VecOf m st.data (B m + BitVec.ofNat 64 240) 8
  row : words st.data.dmem (ptrAt st.data.dmem (B m + BitVec.ofNat 64 240))
    (lenAt st.data.dmem (B m + BitVec.ofNat 64 240)) = firsts (rawL m)

omit [AllocModel] in
theorem nR_le (m : MachineData) : nR m ≤ tot m := Nat.le_add_right _ _

/-- The window is `sorted_firsts`' from a call at the frame's base. -/
theorem winB {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    winBase d 176 120 = W m := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold winBase
  rw [hsp, hW, toNat_below (by rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, h1])]; omega_only [hB, h0, h1]),
    toNat_add_ofNat _ _ (by omega_only [hB, h0, h1]), hB]
  omega_only [h0, h1]

/-- **`sorted_firsts`' precondition** at a call from the frame's base: `out` 24 bytes of the frame at `o`, the claims
data memory, not wrapping, apart from the window and the registry. -/
theorem sfPre {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    (hdf : d.df = false) {o : Nat} (ho1 : 16 ≤ o) (ho2 : o + 24 ≤ 312) (hdi : reg d .rdi = B m + BitVec.ofNat 64 o)
    (hcM : Mapped d.dmem (reg d .rsi) (64 * (reg d .rdx).toNat)) (hcN : NoWrap (reg d .rsi) (64 * (reg d .rdx).toNat))
    (hcW : Apart (reg d .rsi) (64 * (reg d .rdx).toNat) (W m) (stack + 608))
    (hcG : Apart (reg d .rsi) (64 * (reg d .rdx).toNat) base size) (hn : (reg d .rdx).toNat * 64 < 2 ^ 63) :
    Sf.Pre d := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hwb := winB hpre hsp
  have hW' : (MallocKit.W 600 m).toNat = (rspOf m).toNat - (stack + 600) := hW
  have hwm := hpre.stk.wMap
  have hwn := hpre.stk.wNw
  have hwg := hpre.stk.wG
  unfold NoWrap at hBn hwn hcN
  unfold Apart at hBg hwg hcW hcG
  have hs8 : (rspOf d).toNat = (rspOf m).toNat - 304 := by
    rw [hsp, toNat_add_ofNat _ _ (by omega_only [hB, h0, h1]), hB]; omega_only [h0, h1]
  have hdo : (reg d .rdi).toNat = (rspOf m).toNat - 312 + o := by
    rw [hdi, toNat_add_ofNat _ _ (by omega_only [hB, h0, h1, ho2]), hB]
  refine ⟨⟨?_, ?_, ?_, ?_, hdf⟩, ?_, ?_, hn, hcM, hcN, ?_, hcG, ?_, ?_, ?_, ?_, ?_⟩
  · omega_only [hs8, h0, h1]
  · rw [hwb]; exact fun i hi => (hwm.of_kept hk) i (by omega_only [hi])
  · rw [hwb]; exact NoWrap.mono hpre.stk.wNw (by omega_only [])
  · rw [hwb]; exact hpre.stk.wG.mono (by omega_only []) (Nat.le_refl _)
  · refine mapped_sub (hwm.of_kept hk) hpre.stk.wNw ?_ ?_
    · rw [toNat_below (by omega_only [hs8, h0]), hs8, hW']; omega_only [h0, h1]
    · rw [toNat_below (by omega_only [hs8, h0]), hs8, hW']; omega_only [h0, h1]
  · rw [hs8]; have := hpre.al; omega_only [this, h0]
  · unfold Sf.clOf Sf.nOf; rw [hwb]; unfold Apart; unfold W at hcW ⊢; omega_only [hcW]
  · unfold Sf.outOf; rw [hdi]
    exact mapped_sub (hBm.of_kept hk) hBn (by rw [← hdi, hdo, hB]; omega_only [ho1, h0])
      (by rw [← hdi, hdo, hB]; omega_only [ho2, h0, h1])
  · unfold Sf.outOf NoWrap; rw [hdo]; omega_only [ho2, h0, h1]
  · unfold Sf.outOf Apart; rw [hwb, hdo]; unfold W at hW ⊢; rw [hW]; omega_only [ho1, ho2, h0, h1]
  · unfold Sf.outOf Apart; rw [hdo]; rw [hB] at hBg; omega_only [hBg, ho1, ho2, h0, h1]
  · unfold Sf.outOf Sf.clOf Sf.nOf Apart; rw [hdo]; unfold W at hW hcW; rw [hW] at hcW
    omega_only [hcW, ho1, ho2, h0, h1]

end

end

end X86.Pilot.PB
