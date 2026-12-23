module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
public import NativeRustcVmArm.Field.LinSound
public import NativeRustcVm.Transcript.ClimbLevel

/-! Model and address facts used by the climbing and digest loops. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVm.Transcript NativeRustcVm.Transcript.ClimbLevel NativeVm.Model

@[expose] public section

/-- The suffix after loading the leaf nodes, with `n` levels left to climb. -/
def tailRun (root : RootW) (rows : RowsW) (n : Nat) (ns : List NodeW) (s : TState) :
    Option (RowsW × TState) :=
  ((climbLevels n ns).run s).bind fun (top, sh) ↦
    if top.all (·.digest == root.digest) then some (rows, sh) else none

/-- The array for level `j`: even levels in buffer zero, odd levels in buffer one. -/
abbrev nodeArray (m0 : MachineData) (j : Nat) : BitVec 64 :=
  off (merkle m0) (merkleNodesOff (j % 2))

end

public section

/-- Every callee-saved register of `query_openings` has a slot in the frame. -/
theorem slot_of_saved (r : XReg) (h : calleeSaved r = true) : slots.any (·.2 == r) = true := by
  cases r <;> first | rfl | cases h

/-- A read-only body block needs to preserve only SP and memory. -/
theorem BodyAt.of_read {m0 d d' : MachineData} (hf : BodyAt m0 d)
    (hd : d'.dmem = d.dmem) (hsp : d'.regs.SP = d.regs.SP) : BodyAt m0 d' :=
  ⟨⟨by rw [hsp]; exact hf.frame.sp, hd.symm ▸ hf.frame.slot, hd.symm ▸ hf.frame.kept,
      fun r hr hn ↦ by rw [slot_of_saved r hr] at hn; cases hn⟩, hd.symm ▸ hf.same⟩

/-- Either node buffer is wholly inside the `MerkleW`. -/
theorem array_bound (j : Nat) : merkleNodesOff (j % 2) + nodeBytes * queryCap ≤ merkleBytes := by
  have : j % 2 < 2 := Nat.mod_lt _ (by native_decide)
  simp only [merkleNodesOff, merkleBytes, nodeBytes, queryCap]
  omega

section
variable [Host] {k : Nat}

/-- A read-only block of the tail preserves the body, even if it changes a saved register. -/
theorem readBlock (hp : Placed NativeRustcVmArm.Vm.TStateQueryOpenings.code k)
    {st : MachineState} {j : Nat} {b : List Directive} {m0 : MachineData}
    (hb : b.IsInfixAt NativeRustcVmArm.Vm.TStateQueryOpenings.code j) (hne : b ≠ [])
    {e : Env} {S T : SState} {x : Exit}
    (hrun : exec b S = some (T, x)) (hwf : e.WF) (hm : Match e S st.data)
    (hem : e.mem0 = st.data.dmem) (hmem : T.mem = []) (hsp : T.sp = S.sp)
    (hf : BodyAt m0 st.data) (hpc : st.pc = Host.addrOf (k + j))
    {G : MachineState → Prop}
    (cont : ∀ st', Match e T st'.data → st'.data.dmem = st.data.dmem →
      BodyAt m0 st'.data → PcOk e x (Host.addrOf (k + j + b.length)) st' →
        Eventually (step1 Host.exe) G st') :
    Eventually (step1 Host.exe) G st := by
  refine exec_at (infix_of hb hne hp) hrun hwf hpc hm fun st' hm' hc' ↦ ?_
  have hd' := (hm'.dmem_eq hwf hmem).trans hem
  exact cont st' hm' hd' (hf.of_read hd' (hm.sp_eq hm' hsp)) hc'

/-- The register-only case of a read-only block. -/
theorem readRegs (hp : Placed NativeRustcVmArm.Vm.TStateQueryOpenings.code k)
    {st : MachineState} {j : Nat} {b : List Directive} {m0 : MachineData}
    (hb : b.IsInfixAt NativeRustcVmArm.Vm.TStateQueryOpenings.code j) (hne : b ≠ [])
    {T : SState} {x : Exit} (hrun : exec b regsS = some (T, x))
    (hmem : T.mem = []) (hsp : T.sp = .sp) (hf : BodyAt m0 st.data)
    (hpc : st.pc = Host.addrOf (k + j)) {G : MachineState → Prop}
    (cont : ∀ st', Match (Env.ofMachine st.data []) T st'.data → st'.data.dmem = st.data.dmem →
      BodyAt m0 st'.data → PcOk (Env.ofMachine st.data []) x (Host.addrOf (k + j + b.length)) st' →
        Eventually (step1 Host.exe) G st') :
    Eventually (step1 Host.exe) G st := by
  have hwf : (Env.ofMachine st.data []).WF := Env.wf_of trivial .nil
  exact readBlock hp hb hne hrun hwf
    (match_ofMachine trivial rfl trivial trivial trivial trivial) rfl hmem hsp hf hpc cont

end

/-- A level cannot increase the node count. -/
theorem parent_count (ns : List NodeW) (s : TState) {ps : List NodeW} {s' : TState}
    (hr : (climbLevel ns).run s = some (ps, s')) : ps.length ≤ ns.length := by
  induction ns using climbLevel.induct generalizing s ps s' with
  | case1 => rw [run_nil] at hr; cases hr; exact le_rfl
  | case2 x =>
    rw [run_back x [] (by simp)] at hr
    cases hb : backDigest.run s with
    | none => rw [hb] at hr; cases hr
    | some p => rw [hb, Option.bind_some, run_nil] at hr; cases hr; exact le_rfl
  | case3 x y xs hk ih =>
    rw [run_pair x y xs (by simpa using hk)] at hr
    cases ht : (climbLevel xs).run s with
    | none => rw [ht] at hr; cases hr
    | some p =>
      rw [ht] at hr; cases hr
      have := ih s ht
      simp only [List.length_cons]
      omega
  | case4 x y xs hk ih =>
    rw [run_back x (y :: xs) (by intro _ _ he; cases he; simpa using hk)] at hr
    cases hb : backDigest.run s with
    | none => rw [hb] at hr; cases hr
    | some p =>
      rw [hb, Option.bind_some] at hr
      cases ht : (climbLevel (y :: xs)).run p.2 with
      | none => rw [ht] at hr; cases hr
      | some q =>
        rw [ht] at hr; cases hr
        have := ih p.2 ht
        simp only [List.length_cons] at this ⊢
        omega

/-- The first of the remaining climb steps either rejects or gives the next suffix. -/
theorem tail_succ (root : RootW) (rows : RowsW) (n : Nat) (ns : List NodeW) (s : TState) :
    tailRun root rows (n + 1) ns s =
      ((climbLevel ns).run s).bind fun (ps, s') ↦ tailRun root rows n ps s' := by
  unfold tailRun
  rw [climbLevels, StateT.run_bind]
  cases (climbLevel ns).run s <;> rfl

/-- Once at the top, only the digest comparisons remain. -/
theorem tail_zero (root : RootW) (rows : RowsW) (ns : List NodeW) (s : TState) :
    tailRun root rows 0 ns s = if ns.all (·.digest == root.digest) then some (rows, s) else none := rfl

/-- Bit zero selects the buffer. -/
theorem parityBits (n : Nat) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  omega

/-- Finite indices from the 64-bit machine words. -/
theorem toBits_eq {u : UInt64} {n : Nat} (h : u.toNat = n) : u.toBitVec = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt u.toNat_lt]

/-- The next level uses the other buffer. -/
theorem parity_succ (n : Nat) : (n + 1) % 2 = 1 - n % 2 := by omega

/-- The address prepared by `b29` is 32 bytes into the first node. -/
theorem nodeStart (b : BitVec 64) (n : Nat) :
    ((UnOp.apply .trunc .W32 (BitVec.ofNat 64 n &&& 1#64)) * 9040#64 + b) + 1840#64 =
      off (off b (merkleNodesOff (n % 2))) 32 := by
  rw [parityBits]
  have lowParity : UnOp.apply .trunc .W32 (BitVec.ofNat 64 (n % 2)) = BitVec.ofNat 64 (n % 2) := by
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> rw [h] <;> rfl
  rw [lowParity]
  have h := Nat.mod_lt n (by decide : 0 < 2)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
  · rw [h0]; simp [merkleNodesOff, queryCap, nodeBytes, off]; bv_omega
  · rw [h1]; simp [merkleNodesOff, queryCap, nodeBytes, off]; bv_omega

/-- `b29` scales the count by forty (`8 * (n + 4n)`). -/
theorem countBytes (n : Nat) :
    UnOp.apply (.ubfm 61 60) .W64
      (BitVec.ofNat 64 n + UnOp.apply (.shift .LSL 2) .W64 (BitVec.ofNat 64 n)) =
      BitVec.ofNat 64 (40 * n) := by
  rw [NativeRustcVmArm.Field.Lin.ubfm_lsl _ (by native_decide) (by native_decide)]
  simp only [UnOp.apply, low_W64, ext_W64, shiftW]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
  omega

/-- Four equal words give equal digests. -/
theorem digest_eq {x y : LeanVM.Protocol.Digest256} (h0 : x[0] = y[0]) (h1 : x[1] = y[1])
    (h2 : x[2] = y[2]) (h3 : x[3] = y[3]) : x = y := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> assumption

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
