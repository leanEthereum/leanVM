module

public import X86.Pilot.WitPH343Kit2

/-!
# `Witness::prove`'s head: a call writing its stack window and a block, split

`midS st1 st2 p n`: the state after the call with the block's bytes as at the call. A call from a call site
(`CS`) that wrote only its window below the call and the block `p` is a call with frame `CX m 32 0 w` to `midS`
(`midSt`), then a write of the block (`BW`) to the state after the call.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt PsBytes)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- The state after a call with the block's bytes put back as at the call. -/
def midS (st1 st2 : MachineState) (p : BitVec 64) (n : Nat) : MachineState :=
  { data := { st2.data with dmem := patch st2.data.dmem st1.data.dmem p n }, pc := st2.pc }

section
variable [XHostV] [AllocModel]

/-- **A call writing its window and a block, split.** -/
theorem midSt {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) {L : Nat}
    (h : CS m L st st1) {w : Nat} (hx : CXOk K 32 0 w) {p : BitVec 64} {n : Nat} (hfr : FreshB m p n)
    (hnw : NoWrap p n) (hg : Apart p n base size) (hnp : NPs m st.data.dmem p n)
    (hf : SameOutside st1.data.dmem st2.data.dmem
      fun q => InRange (G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 w) w q ∨ InRange p n q)
    (hk : Kept st1.data.dmem st2.data.dmem) (hdf : st2.data.df = st1.data.df) :
    SameOutside st1.data.dmem (midS st1 st2 p n).data.dmem (CX m 32 0 w st1.data) ∧
      Kept st1.data.dmem (midS st1 st2 p n).data.dmem ∧
      (∀ q, live (midS st1 st2 p n).data.dmem q = live st1.data.dmem q) ∧
      CallFrame st.data (PB m) (svWs m) (midS st1 st2 p n).data ∧ BW m p n (midS st1 st2 p n) st2 := by
  have hn : n ≤ 2 ^ 64 := by unfold NoWrap at hnw; have := p.isLt; omega
  obtain ⟨f1, f2, k1, k2⟩ := splitMid hn hf hk
  have gm := geo hpre (by omega)
  have hg' := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hw := hx.w24
  have eW := cx_w hK hpre hw
  obtain ⟨-, wN, wG⟩ := stackPart hpre (b := G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 w) (n := w)
    (by rw [eW]; omega) (by rw [eW]; omega)
  have fm : SameOutside st1.data.dmem (midS st1 st2 p n).data.dmem (CX m 32 0 w st1.data) :=
    f1.mono fun q hq => .inr (.inr (.inr hq))
  have hlv : ∀ q, live (midS st1 st2 p n).data.dmem q = live st1.data.dmem q :=
    live_eq f1 fun i hi hx' => not_inRange_of_apart wG.symm base_nw wN hi hx'
  refine ⟨fm, k1, hlv, CallFrame.keep (hcCf hK hpre bd h) fm (hcWs hK hpre bd h hx) hdf k1,
    ⟨rfl, k2, f2, rfl, hfr, hnw, hg, nps_keep (hcPsSame hK hpre bd sep h hx fm) hnp⟩⟩

end

end

end X86.Pilot.WitPHead
