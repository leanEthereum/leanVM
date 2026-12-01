module

public import X86.Pilot.FvPHdErr2
public import X86.Pilot.PSumImg
public import X86.Cfg.Tac2

/-!
# `leanvm_fv_prove`'s guest: `Program::from`'s call

`AtFrom`: `w512`'s call leaf is `Program::from`'s entry: RSP the call slot, RDI the result's slot at 11792, RSI the
compiled program built at 1920 (the instructions' and hints' headers copied, the empty vectors), the walk's writes
within the slot and the 120 bytes at 1920; RBX the slot, RBP and R12 to R15 kept (`atFrom_of`). `img_at`: the image
is loaded wherever only writable bytes and bytes not data memory at the entry changed.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **The image is loaded** where only writable bytes and bytes not data memory at the entry changed. -/
theorem img_at (hpre : Pre K Kn M m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)) : ImageLoaded d :=
  Loaded.of_sameOutside hpre.image hf ((DataTree.All.and hpre.image (PSumImg.imgAll hpre.imgSep)).imp
    fun _ _ _ ⟨hd, hs⟩ i hi hw => by
      rcases hw with h | h
      · exact hs i hi h
      · have := SOCImg.DirsAt.mapped hd i hi
        rw [h] at this
        exact absurd this (by decide))

/-- The walk's writes before `Program::from`: the call slot, the compiled program at 1920. -/
def WrF (m : MachineData) (q : BitVec 64) : Prop := InRange (G m - 8#64) 8 q ∨ InRange (fa m 1920) 120 q

/-- **`Program::from`'s entry** after 512's memory `d`. -/
structure AtFrom (m : MachineData) (d : DataMem) (mc : MachineData) : Prop where
  rsp : rspOf mc = G m - 8#64
  rdi : reg mc .rdi = fa m 11792
  rsi : reg mc .rsi = fa m 1920
  df : mc.df = false
  wr : SameOutside d mc.dmem (WrF m)
  kept : Kept d mc.dmem
  w0 : word mc.dmem (fa m 1920) = word d (fa m 480)
  w8 : word mc.dmem (fa m 1928) = word d (fa m 488)
  w16 : word mc.dmem (fa m 1936) = word d (fa m 496)
  w24 : word mc.dmem (fa m 1944) = word d (fa m 6384)
  w32 : word mc.dmem (fa m 1952) = word d (fa m 6392)
  w40 : word mc.dmem (fa m 1960) = word d (fa m 6400)
  w48 : word mc.dmem (fa m 1968) = 0
  w56 : word mc.dmem (fa m 1976) = 8
  w64 : word mc.dmem (fa m 1984) = 0
  w72 : word mc.dmem (fa m 1992) = 0
  w80 : word mc.dmem (fa m 2000) = 4
  w88 : word mc.dmem (fa m 2008) = 0

end

end

end X86.Pilot.FvPHd
