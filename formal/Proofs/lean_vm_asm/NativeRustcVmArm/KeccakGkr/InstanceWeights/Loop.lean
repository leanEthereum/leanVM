module

public import NativeRustcVmArm.KeccakGkr.InstanceWeights.Items

/-! The two counted loops fill the sixteen weight elements without touching the powers or count. -/

namespace NativeRustcVmArm.KeccakGkr.InstanceWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.InstanceWeights NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)

@[expose] public section

abbrev fb (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 frameBytes
abbrev buf (m0 : MachineData) : BitVec 64 := fb m0 + BitVec.ofNat 64 bufOff
abbrev dst (m0 : MachineData) (j : Nat) : BitVec 64 := fb m0 + BitVec.ofNat 64 (dataOff + 24 * j)
abbrev input (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
abbrev result (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
abbrev scalar (m0 : MachineData) : EW := NativeRustcVm.ewOf m0.dmem (input m0)
abbrev outs (m0 : MachineData) : List Region := [⟨result m0, 392⟩]
abbrev ins {L : Kraken.Labels} (m0 : MachineData) : List Region := [ewsRegion (input m0) 1, embedRegion]

/-- The prologue's seven saved words above the locals. -/
def slots : List (Nat × XReg) :=
  [(1032, .X19), (1024, .X20), (1016, .X21), (1008, .X22), (1000, .X23), (992, .X30), (976, .X29)]

abbrev Body (m0 st : MachineData) : Prop := Frame m0 frameBytes instanceWeightsStack slots (outs m0) st

/-- Fixed data that each iteration still finds in place. -/
structure Contents (m0 st : MachineData) : Prop where
  powers : NativeRustcVm.EWsAt st.dmem (fb m0 + BitVec.ofNat 64 powOff) (powers (scalar m0) 24).toList
  count : NativeRustcVm.WordAt st.dmem (buf m0) 16

/-- Loop head: the completed prefix, and the pointers/counters the next mask uses. -/
structure Inv [Kraken.Labels] (m0 : MachineData) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  contents : Contents m0 st
  weights : ∀ i < j, NativeRustcVm.EWAt st.dmem (dst m0 i) ((keccakInstanceWeights (scalar m0)).getD i 0)
  x8 : st.regs.X8.toBitVec = embedRegion.addr
  x9 : st.regs.X9.toBitVec = fb m0 + BitVec.ofNat 64 32
  x10 : st.regs.X10.toBitVec = 1#64
  x11 : st.regs.X11.toBitVec = BitVec.ofNat 64 j
  x12 : st.regs.X12.toBitVec = 2#64
  x19 : st.regs.X19 = m0.regs.X0
  x20 : st.regs.X20.toBitVec = dst m0 0
  x21 : st.regs.X21.toBitVec = 24#64

end

public section

variable {L : Kraken.Labels} {m0 st : MachineData}

theorem slots_le : ∀ p ∈ slots, 976 ≤ p.1 ∧ p.1 + 8 ≤ frameBytes := by decide

theorem slots_le' : ∀ p ∈ slots, p.1 + 8 ≤ frameBytes := fun p hp ↦ (slots_le p hp).2

theorem free_ok : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → r ∈ [XReg.X24, .X25, .X26, .X27, .X28] := by
  intro r hr hn
  cases r <;> simp_all [calleeSaved, slots]

theorem hFrame : frameBytes ≤ instanceWeightsStack := by decide

theorem frameOk (hS : StackOk m0 instanceWeightsStack) : Region.Ok m0.dmem ⟨fb m0, frameBytes⟩ :=
  let ⟨hm, hn, _⟩ := frame_ok hS hFrame
  ⟨hm, hn⟩

theorem localOk (hS : StackOk m0 instanceWeightsStack) (hb : Body m0 st) {o n : Nat} (h : o + n ≤ frameBytes) :
    Region.Ok st.dmem ⟨fb m0 + BitVec.ofNat 64 o, n⟩ :=
  let ⟨hm, hn⟩ := sub_ok (frameOk hS) h
  ⟨Mapped.kept' hm hb.kept, hn⟩

theorem areas (h : InstanceWeightsPre m0) : Areas m0 instanceWeightsStack (outs m0) (ins (L := L) m0) := h.2.2

theorem wsOff (h : InstanceWeightsPre m0) : WsOff m0 instanceWeightsStack (outs m0) := wsOff_of_areas (areas h) h.1

theorem bodyMatch (hS : StackOk m0 instanceWeightsStack) (hb : Body m0 st) :
    Match (Env.ofMachine st [(fb m0, frameBytes)]) bodyS st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hFrame rfl, trivial⟩
    (by rw [hb.sp]; exact (NativeRustcVm.addr_add_zero _).symm) trivial trivial trivial trivial

theorem bodyWF (hS : StackOk m0 instanceWeightsStack) (hb : Body m0 st) :
    (Env.ofMachine st [(fb m0, frameBytes)]).WF :=
  wf_one (Mapped.kept' (frameOk hS).1 hb.kept) (frameOk hS).2

theorem local_apart (hS : StackOk m0 instanceWeightsStack) {o n : Nat} (hn : 0 < n)
    (h : o + n ≤ frameBytes) {a : BitVec 64} {size : Nat} (hsz : 0 < size) (ha : NoWrap a size)
    (hap : Apart (stackBelow m0 instanceWeightsStack) instanceWeightsStack a size) :
    Apart (fb m0 + BitVec.ofNat 64 o) n a size := by
  have he : fb m0 + BitVec.ofNat 64 o = stackBelow m0 instanceWeightsStack +
      BitVec.ofNat 64 (instanceWeightsStack - frameBytes + o) := by
    change (m0.regs.SP.toBitVec - 1040#64) + BitVec.ofNat 64 o =
      (m0.regs.SP.toBitVec - 1712#64) + BitVec.ofNat 64 (672 + o)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have hbase : m0.regs.SP.toBitVec - 1040#64 = m0.regs.SP.toBitVec - 1712#64 + 672#64 := by
      bv_omega
    rw [hbase]
  rw [he]
  have := Apart.sub (o := instanceWeightsStack - frameBytes + o) (o' := 0) (n := n) (n' := size)
    hap (noWrap_stackBelow hS) ha (by have := hFrame; omega) (by omega) hn hsz
  rwa [NativeRustcVm.addr_add_zero] at this

theorem embedOk (h : InstanceWeightsPre m0) (hb : Body m0 st) : Region.Ok st.dmem ⟨embedRegion.addr, 128⟩ := by
  obtain ⟨hm, hn⟩ := Areas.ok (areas h) (r := embedRegion) (Or.inr (by simp))
  have he : embedRegion.size = 128 := embed_length
  exact ⟨Mapped.kept' (he ▸ hm) hb.kept, he ▸ hn⟩

theorem local_apart_embed (h : InstanceWeightsPre m0) {o n : Nat} (hn : 0 < n)
    (hle : o + n ≤ frameBytes) : Apart (fb m0 + BitVec.ofNat 64 o) n embedRegion.addr 128 := by
  have he : embedRegion.size = 128 := embed_length
  have ha := Areas.stack_rs (areas h) (r := embedRegion) (by simp)
  have hk := (Areas.ok (areas h) (r := embedRegion) (Or.inr (by simp))).2
  rw [he] at hk ha
  exact local_apart h.1 hn hle (by decide) hk ha

theorem masksAt (h : InstanceWeightsPre m0) (hb : Body m0 st) :
    NativeRustcVm.WordsAt st.dmem embedRegion.addr rmfeEmbedW.toList := by
  have ht := hb.bytesAt (areas h) h.1 (r := embedRegion) (o := 0) (by simp) (Nat.zero_add _).le
    (by rw [NativeRustcVm.addr_add_zero]; exact h.2.1)
  rwa [NativeRustcVm.addr_add_zero] at ht

end

end NativeRustcVmArm.KeccakGkr.InstanceWeights
