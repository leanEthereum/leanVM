module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Defs

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region EWsAt WordAt)
open NativeRustcVm.KeccakGkr (off)

@[expose] public section

/-- The check's callees may write below the opening's frame, not in it. -/
abbrev Below (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (stackBelow m0 keccakOpenStack) keccakOpenStack q ∧ q.toNat < (fbA m0).toNat

structure Stable (m0 orig m : MachineData) : Prop where
  same : SameOutside orig.dmem m.dmem (Below m0)
  kept : Kept orig.dmem m.dmem
end

public section

variable {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 orig m : MachineData}

/-- Turn the array value in a readable slice into the value used by a callee's model. -/
theorem slice_eq {q : BitVec 64} {xs : Array EW} {p n : UInt64}
    (h : EWsAt m.dmem q xs.toList) (hp : p.toBitVec = q) (hn : n.toNat = xs.size) :
    slice m p n = xs := by
  unfold slice
  rw [hp, hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt h, Array.toArray_toList]

/-- The array at a slice's offset, truncated to the requested bounds. -/
theorem ewsAt_extract {d : DataMem} {b : BitVec 64} {xs : Array EW} (h : EWsAt d b xs.toList)
    (lo hi : Nat) : EWsAt d (off b (16 * lo)) (xs.extract lo hi).toList := by
  apply ElemsAt.ewsAt
  intro j hj
  rw [Array.length_toList, Array.size_extract] at hj
  have hj' : j + lo < xs.size := by omega
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract,
    ite_eq_left (show j < min hi xs.size - lo from hj), ← Array.getD_eq_getD_getElem?,
    NativeRustcVm.addr_add_add, show 16 * lo + 16 * j = 16 * (lo + j) by omega]
  exact ewsAt_getD h (by omega)

/-- The bytes of an external region are unchanged by the leaf calls in the check. -/
theorem keep_bytes {q b : BitVec 64} {n o : Nat} {bs : List UInt8}
    (hS : StackOk m0 keccakOpenStack) (hs : Stable m0 orig m)
    (hap : Apart b n (stackBelow m0 keccakOpenStack) keccakOpenStack)
    (hn : NoWrap b n) (hsize : o + bs.length ≤ n) (hq : q = off b o)
    (hbs : NativeRustcVm.BytesAt orig.dmem q bs) : NativeRustcVm.BytesAt m.dmem q bs := by
  subst q
  refine hbs.of_sameOutside hs.same fun i hi ⟨hin, _⟩ ↦ ?_
  rw [NativeRustcVm.addr_add_add] at hin
  exact NativeRustcVm.Apart.not_inRange_add hap hn (noWrap_stackBelow hS) (by omega) hin

/-- The frame itself is above the check's leaf scratch space. -/
theorem frame_not_below (hS : StackOk m0 keccakOpenStack) {o i : Nat} (hi : o + i < 272) :
    ¬ Below m0 (loc m0 o + BitVec.ofNat 64 i) := by
  obtain ⟨_, hn, _⟩ := frame_ok hS frame_le
  have hn' : (fbA m0).toNat + 272 ≤ 2 ^ 64 := hn
  intro ⟨_, hlt⟩
  change (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat < (fbA m0).toNat at hlt
  rw [NativeRustcVm.addr_add_add, NativeRustcVm.toNat_add_ofNat (by omega)] at hlt
  omega


variable [Host]

/-- Execute a leaf and keep the opening body, protected memory, and callee-saved registers. -/
theorem leaf {l : Label} {env : Env} {st : MachineState} {next : Int64} {N : Nat}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (h : KeccakOpenPre a s inst first claim iw m0) (hle : 272 + N ≤ keccakOpenStack)
    (hb : Body m0 st.data) (hs : Stable m0 orig st.data)
    (hpc : PcOk env (.call l) next st) (spec : Spec (Labels.label l) P Q) (hpre : P st.data)
    (hpost : ∀ m', Q st.data m' →
      SameOutside st.data.dmem m'.dmem (InRange (stackBelow st.data N) N) ∧ Saved st.data m')
    (cont : ∀ z, z.pc = next → Body m0 z.data → Stable m0 orig z.data →
      Q st.data z.data → Saved st.data z.data → Eventually (step1 Host.exe) R z) :
    Eventually (step1 Host.exe) R st := by
  refine call_then hpc spec hpre fun z hz hq ↦ ?_
  obtain ⟨hmem, hsv⟩ := hpost z.data hq
  have hzbody := hb.call h.1 hle (fun p hp ↦ (slots_le p hp).2)
    (wsOff_of_areas (pre_areas h) h.1) hmem (fun _ hp ↦ .inl hp) hsv
  refine cont z hz hzbody ⟨NativeRustcVm.SameOutside.trans' hs.same
    (NativeRustcVm.SameOutside.mono hmem fun q hq ↦ ⟨hb.stack_in h.1 hle hq, ?_⟩),
    fun q hq ↦ hsv.2.2 q (hs.kept q hq)⟩ hq hsv
  have hS := hb.stackOk h.1 (by decide) hle
  have hr := (NativeRustcVm.inRange_iff (noWrap_stackBelow hS)).mp hq
  rw [show (stackBelow st.data N).toNat = st.data.regs.SP.toBitVec.toNat - N from
    NativeRustcVm.toNat_sub_ofNat hS.2.1] at hr
  change q.toNat < (m0.regs.SP.toBitVec - 272#64).toNat
  rw [← hb.sp]
  have hN : N ≤ st.data.regs.SP.toBitVec.toNat := hS.2.1
  omega

omit [Host] in
/-- Empty output of contracts for two-slice arithmetic means only the stack changes. -/
theorem changes_stack {m m' : MachineData} {n : Nat} (h : Changes m m' n 0 0) :
    SameOutside m.dmem m'.dmem (InRange (stackBelow m n) n) :=
  NativeRustcVm.SameOutside.mono h fun _ hq ↦ hq.elim (fun h0 ↦ by
    change ( _ - _ : BitVec 64).toNat < 0 at h0
    omega) id

/-- A register obtained by a direct register move in a block. -/
theorem moved {m m' : MachineData} {es : List (BitVec 64 × Nat)} {S : SState} {r r' : XReg}
    (hm : Match (Env.ofMachine m es) S m') (he : S.reg r = some (.reg r')) :
    m'.regs.getXReg r = m.regs.getXReg r' := UInt64.toBitVec_inj.mp (hm.regs r _ he)

/-- A register obtained by loading a word from the frame. -/
theorem loaded {m m' : MachineData} {o : Nat} {v : UInt64} {S : SState} {r : XReg}
    (hm : Match (Env.ofMachine m [(fbA m0, 296)]) S m') (he : S.reg r = some (.load 0 o 8))
    (hw : WordAt m.dmem (loc m0 o) v) : m'.regs.getXReg r = v :=
  UInt64.toBitVec_inj.mp ((hm.regs r _ he).trans (Sumcheck.load_word hw))

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
