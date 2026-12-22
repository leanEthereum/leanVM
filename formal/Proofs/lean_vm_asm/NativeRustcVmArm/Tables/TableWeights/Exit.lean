module

public import NativeRustcVmArm.Tables.TableWeights.Entry
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcArm.Hasher.Bytes

/-! Return the six weights by copying their 144 contiguous bytes out of the frame. Only this
final call writes outside the stack, so the input slices may alias the caller's output. -/

namespace NativeRustcVmArm.Tables.TableWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.TableWeights NativeVm.Model NativeRustcVm.Tables

public section

abbrev CopySpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

variable [Host] {m0 : MachineData} {k : Nat}

theorem copyOut (hp : Placed code k) (hmcp : CopySpec) (hpre : TableWeightsPre m0)
    {st : MachineState} (pc : st.pc = Host.addrOf (k + b12Offset)) (f : Finished m0 st.data) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hst := hpre.1
  have hwf := wfFrame hst f.1.frame.kept
  have hw := f.2
  let ws := (W m0 (n m0)).toList
  have hlen : ws.length = 6 := by simp only [ws, Array.length_toList, size_W]
  have hws : NativeRustcVm.EWsAt st.data.dmem (off (fb m0) 80) ws := by
    apply NativeRustcVm.ewsAt_iff.mpr
    intro j hj
    have hj' : j < 6 := by rwa [hlen] at hj
    rw [show off (fb m0) 80 + BitVec.ofNat 64 (24 * j) = off (fb m0) (weightOff j) from off_off ..]
    have he := hw ⟨j, hj'⟩
    simp only [Nat.not_lt_zero, ↓reduceIte] at he
    have hW : j < (W m0 (n m0)).size := by rw [size_W]; exact hj'
    rw [getD_of_lt hW] at he
    simpa only [ws, Array.getElem_toList] using he
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwf pc (matchFrame hst f.1.frame)
    fun v hv pcv ↦ ?_
  have hd : v.data.dmem = st.data.dmem := hv.dmem_eq hwf rfl
  have hf := f.1.frame.of_block hwf hv (by native_decide) slots_le
  have x0 : v.data.regs.X0.toBitVec = out m0 :=
    (hv.regs .X0 (.load 0 16 8) rfl).trans ((load_fw 16).trans (f.1.fields (16, out m0) (by left)))
  have x1 : v.data.regs.X1.toBitVec = off (fb m0) 80 := hv.regs .X1 (.ptr 0 80) rfl
  have x2 : v.data.regs.X2.toNat = 144 := by
    rw [← UInt64.toNat_toBitVec, show v.data.regs.X2.toBitVec = 144#64 from hv.regs .X2 (.lit 144) rfl]
    rfl
  have hn := frame_nw hst
  have ha := apart_frame hpre.2.2.1 hst.2.1 frame_le
  have hfn : (fb m0).toNat + F ≤ 2 ^ 64 := hn
  have hsrc : (off (fb m0) 80).toNat = (fb m0).toNat + 80 := toNat_off (by have : F = 368 := rfl; omega)
  have hlo : (fb m0).toNat ≤ (off (fb m0) 80).toNat := by rw [hsrc]; omega
  have hhi : (off (fb m0) 80).toNat + 144 ≤ (fb m0).toNat + F := by
    rw [hsrc]
    change (fb m0).toNat + 80 + 144 ≤ (fb m0).toNat + 368
    omega
  have hmcpPre : MemcpyPre v.data := by
    unfold MemcpyPre
    rw [x0, x1, x2]
    exact ⟨fun i hi ↦ hf.kept _ (hpre.2.1.1 i hi), mapped_off (fmap hst hf.kept) (by native_decide),
      hpre.2.1.2, NativeRustcVm.NoWrap.sub hn (by native_decide),
      NativeRustcVm.Apart.mono_right ha hlo hhi⟩
  refine call_then pcv hmcp hmcpPre fun u pcu ⟨_, hcp, hso, hsv⟩ ↦ ?_
  change NativeRustcVm.BytesAt u.data.dmem v.data.regs.X0.toBitVec
    (NativeRustcArm.bytesOf v.data.dmem v.data.regs.X1.toBitVec v.data.regs.X2.toNat) at hcp
  rw [x0, x1, x2, hd] at hcp
  have wsLen : (ws.flatMap NativeRustcVm.ewBytes).length = 144 := by
    rw [NativeRustcVm.length_ewsBytes, hlen]
  have copyEq := NativeRustcArm.Hasher.bytesOf_of_bytesAt (show NativeRustcArm.BytesAt _ _ _ from hws)
  rw [wsLen] at copyEq
  rw [copyEq] at hcp
  have hso' : SameOutside v.data.dmem u.data.dmem (InRange (out m0) 144) := by
    change SameOutside v.data.dmem u.data.dmem (InRange v.data.regs.X0.toBitVec v.data.regs.X2.toNat) at hso
    rwa [x0, x2] at hso
  have fr := hf.call hsv hso' (fun _ hx ↦ not_inRange_of_apart ha hpre.2.1.2 hn hx) hn slots_le
  have hsame : Changes m0 u.data tableWeightsStack (out m0) 144 := by
    rw [hd] at hso'
    exact (NativeRustcVm.SameOutside.trans f.1.same hso').mono fun _ h ↦ h.elim Or.inr Or.inl
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) run_b13 (wfFrame hst fr.kept)
    (pcu.trans (by rw [Nat.add_assoc, b12_next])) (matchFrame hst fr) fun z hz pcz ↦ .done _ ?_
  have hd' : z.data.dmem = u.data.dmem := hz.dmem_eq (wfFrame hst fr.kept) rfl
  obtain ⟨hsv', hsl⟩ := fr.epilogue (wfFrame hst fr.kept) hz (by native_decide)
  have x30 : z.data.regs.X30 = m0.regs.X30 := hsl (280, .X30) (by simp [slots])
  refine ⟨?_, ?_, ?_, hsv'⟩
  · simp only [PcOk] at pcz
    rw [pcz, retOf, retOf, x30]
  · rw [hd']
    show NativeRustcVm.EWsAt u.data.dmem (out m0) (tableWeights (H m0) (E m0) (P m0)).toList
    rw [tableWeights_eq, size_P]
    exact hcp
  · change SameOutside m0.dmem z.data.dmem (fun q ↦
      InRange (out m0) 144 q ∨ InRange (stackBelow m0 tableWeightsStack) tableWeightsStack q)
    rw [hd']
    exact hsame

end
end NativeRustcVmArm.Tables.TableWeights
