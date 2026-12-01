module

public import X86.Pilot.FvPSteps
public import X86.Pilot.FvPOutWalks
public import X86.Sym.Gf2

/-!
# `leanvm_fv_prove`: the tail's drops

One step per walk of the tail (`FvPOutWalks`), from a point (`TP`) to the next: each `free` of a nonzero capacity's
buffer or drop is the first pending drop, made by `leafDrop`; a skipped `free` is `leafAt`. The error's index rides in
RBX's low byte (`low .W8`), set at 1581 and moved to RAX at 1258 (`toErr`). The steps keep the callee-saved registers
but where they say.
-/

namespace X86.Pilot.FvPOut

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOutWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHostV] [AllocModel]
variable {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- Frame words a step keeps: off the word at 32, within the frame. -/
def WsOk (ws : List (Nat × BitVec 64)) : Prop := ∀ w ∈ ws, (w.1 + 8 ≤ 32 ∨ 40 ≤ w.1) ∧ w.1 + 8 ≤ frame

/-- The callee-saved registers kept. -/
def CS (st st' : MachineState) : Prop := ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r

omit [XHostV] [AllocModel] in
theorem CS.trans {st1 st2 st3 : MachineState} (h1 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r)
    (h2 : ∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r) : CS st1 st3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

omit [XHostV] in
theorem optF_zero (a : BitVec 64) (L : List Pd) : optF 0 a ++ L = L := by simp [optF]
omit [XHostV] in
theorem optF_ne {c : BitVec 64} (a : BitVec 64) (L : List Pd) (h : c ≠ 0) : optF c a ++ L = frP a :: L := by
  unfold optF
  split
  · exact absurd ‹_› h
  · rfl

/-- A frame word as a walk loads it, from the point's words. -/
theorem ld {ws : List (Nat × BitVec 64)} {st : MachineState} (hpre : Pre K Kn M m) (hk : Kept m.dmem st.data.dmem)
    (hw : WordsAt st.data.dmem (G m) ws) {o : Nat} {v : BitVec 64} (hv : (o, v) ∈ ws) (ho : o + 24 ≤ 19680)
    (ret : BitVec 64) : (E m st.data ret).load 0 (o + 16) 8 = v :=
  (E_load hpre hk ret ho).trans (hw _ hv)

omit [XHostV] [AllocModel] in
theorem fa_ptr (m : MachineData) (o : Nat) : G m - 16#64 + BitVec.ofNat 64 (o + 16) = fa m o := by
  unfold fa; bv_omega

omit [XHostV] in
theorem rsi_not {p : Pd} (h : p.C.args = [.rdi]) : Reg64.rsi ∈ p.C.args → False := by rw [h]; simp

omit [AllocModel] in
theorem cs_of {d d1 : MachineData} {ret : BitVec 64} {S : SState} (hm : Match (E m d ret) S d1)
    (h : csK S = true) : ∀ r, calleeSaved r = true → reg d1 r = reg d r := cs_keep h hm

end

end

end X86.Pilot.FvPOut
