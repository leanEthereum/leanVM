module

public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.Whir.NextLevel.Ops
public import NativeRustcVmArm.Whir.RowsMove
public import NativeRustcVm.Layout.RepLemmas
public import NativeRustcVm.Arrays.ReadLemmas
public meta import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Whir.NextLevel.Exec

/-! Move the authenticated rows descriptor out of the scratch reused for the closure environment. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (EWAt EWsAt WordAt)
open NativeRustcVm.Layout (Same)
open NativeRustcVmArm.Whir.Levels (copy_bytes rowsAt_move)

set_option Elab.async false
sym_block suffix_b14 := exec b14 fS

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData}

/-- The frame lies in the entry stack. -/
theorem frameStack (h : NextLevelPre a s level w m0) {q : BitVec 64}
    (hq : InRange (base m0 272) 272 q) : InRange (stackBelow m0 nextLevelStack) nextLevelStack q := by
  have hq' : InRange (loc m0 0) 272 q := by simpa only [loc, off_zero] using hq
  exact suffixLocal h (by decide : 0 + 272 ≤ 272) hq'

/-- A write anywhere in the entry stack cannot reach the transcript or its backing area. -/
theorem stackAway (h : NextLevelPre a s level w m0) {q : BitVec 64}
    (hq : InRange (stackBelow m0 nextLevelStack) nextLevelStack q) :
    ¬InRange (tA m0) tstateBytes q ∧ ¬InRange a.addr a.size q := by
  have c := ctx h
  have hn := base_noWrap c.hN
  exact ⟨NativeRustcVm.Apart.not_inRange c.tok.1.symm hn c.fp.1.2 hq,
    NativeRustcVm.Apart.not_inRange c.tok.2.1.symm hn c.fp.2.1.2 hq⟩

/-- The leaf positions in Merkle scratch cannot overlap the entry stack. -/
theorem merkleAway (h : NextLevelPre a s level w m0) {q : BitVec 64}
    (hq : InRange (stackBelow m0 nextLevelStack) nextLevelStack q) :
    ¬InRange (merkleA m0) (8 * queryCap) q := by
  have ho := (whirOut_sub (whirOut h) (o := merkleOff) (k := 8 * queryCap) (by native_decide)).1
  exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.1.symm (base_noWrap (ctx h).hN) ho.2.1 hq

/-- The fold challenges used by this level are the stored suffix of WHIR's alpha buffer. -/
theorem alphasAt {d : Mem 64} (h : NextLevelPre a s level w m0)
    (hw : WhirStateAt d (pA m0) w) :
    EWsAt d (off (pA m0) (32 + 24 * m0.regs.X6.toNat)) (alphas m0 w).toList := by
  let j := m0.regs.X6.toNat
  have hj : j ≤ w.alphas.toList.length := by simpa using (input h).foldStart
  have hboth : EWsAt d (off (off (pA m0) alphasOff) 8)
      (w.alphas.toList.take j ++ w.alphas.toList.drop j) := by
    rw [List.take_append_drop]
    exact hw.alphas.2.2
  have hdrop := (NativeRustcVm.ewsAt_append_iff.1 hboth).2
  rw [List.length_take, Nat.min_eq_left hj] at hdrop
  rw [show (alphas m0 w).toList = w.alphas.toList.drop m0.regs.X6.toNat by
    simp [alphas, Array.toList_extract]]
  simpa only [alphasOff, off_off, off, NativeRustcVm.addr_add_add] using hdrop

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat} {point : Array EW} {qs : Array UInt64} {v lam : EW}

/-- Copy the six authenticated descriptor words; the Merkle positions and proof bytes stay put. -/
theorem copyRows (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hmc : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {st : MachineState} {rws : RowsW} {s' : TState} (hpc : st.pc = Host.addrOf (k + b14Offset))
    (ho : Opened a m0 w point v lam qs rws s' 96 st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b15Offset) → Opened a m0 w point v lam qs rws s' 48 st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have c := ctx h
  have hm := mF (rs := []) h ho.fr
  refine blk hp h b14_in_code (by simp [b14]) suffix_b14 (wfF h ho.fr) hm
    (by native_decide) rfl (by native_decide) ho.fr hpc fun st1 hm1 hpc1 hf1 _ ↦ ?_
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq (wfF h ho.fr) rfl
  have h0 : st1.data.regs.X0.toBitVec = loc m0 48 := hm1.regs .X0 (.ptr 0 48) rfl
  have h1 : st1.data.regs.X1.toBitVec = loc m0 96 := hm1.regs .X1 (.ptr 0 96) rfl
  have h2 : st1.data.regs.X2.toNat = 48 := congrArg BitVec.toNat (hm1.regs .X2 (.lit 48) rfl)
  have hle : 272 + 0 ≤ nextLevelStack := by native_decide
  have hd48 := locIn h hf1 hle (o := 48) (n := 48) (by native_decide)
  have hs48 := locIn h hf1 hle (o := 96) (n := 48) (by native_decide)
  have ha : Apart (loc m0 48) 48 (loc m0 96) 48 := by
    unfold Apart; rw [loc_toNat (hN8 h) (by native_decide), loc_toNat (hN8 h) (by native_decide)]; omega
  have hpre : MemcpyPre st1.data := by
    unfold MemcpyPre; rw [h0, h1, h2]
    exact ⟨hd48.1.1, hs48.1.1, hd48.1.2, hs48.1.2, ha⟩
  have hr1 := ho.regs.block hm hm1 (by native_decide)
  simp only [PcOk] at hpc1
  rw [Nat.add_assoc, b14_next] at hpc1
  have hpostShape : ∀ m2, MemcpyPost st1.data m2 →
      BytesAt m2.dmem (loc m0 48) (NativeRustcArm.bytesOf st1.data.dmem (loc m0 96) 48) ∧
      SameOutside st1.data.dmem m2.dmem (InRange (loc m0 48) 48) ∧ Saved st1.data m2 := by
    intro m2 hp
    have hb := hp.2
    change BytesAt m2.dmem st1.data.regs.X0.toBitVec
      (NativeRustcArm.bytesOf st1.data.dmem st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat) ∧ _ at hb
    simpa only [h0, h1, h2] using hb
  refine ncall c hf1 (N' := 0) (o := 48) (n := 48) hle (by native_decide) hmc hpc1 hpre
    (fun m2 hm2 ↦ ⟨NativeRustcVm.SameOutside.mono (hpostShape m2 hm2).2.1 (fun _ hq ↦ .inr (.inl hq)),
      (hpostShape m2 hm2).2.2⟩) fun m2 hf2 hpost _ hregs ↦ ?_
  obtain ⟨hb, hs, hsv⟩ := hpostShape m2 hpost
  have hsN := fun q hq ↦ suffixLocal h (by decide : 48 + 48 ≤ 272) (q := q) hq
  have hV := localEW_keep h hf1 hle (by decide : 48 + 48 ≤ 272) (by decide : 0 + 24 ≤ 272)
    (by native_decide) hs (fun _ hq ↦ .inr (.inl hq)) (hd ▸ ho.ood)
  have hL := localEW_keep h hf1 hle (by decide : 48 + 48 ≤ 272) (by decide : 24 + 24 ≤ 272)
    (by native_decide) hs (fun _ hq ↦ .inr (.inl hq)) (hd ▸ ho.lambda)
  have hpay := payload_keep h hs (fun q hq ↦ .inl (hsN q hq)) (hd ▸ ho.payload)
  have ht := (show TStateAt st1.data.dmem (tA m0) a s' from hd ▸ ho.ts).frame hsv.2.2
    (fun q hq ↦ stackAway h (hsN q hq)) hs
  have hsa : Same st1.data.dmem m2.dmem a.addr a.size :=
    Same.of_sameOutside hs fun i hi hq ↦
      (stackAway h (hsN _ hq)).2 (NativeRustcVm.inRange_add hi (Nat.le_trans (Nat.le_add_left _ _) c.fp.2.1.2))
  have hsm : Same st1.data.dmem m2.dmem (merkleA m0) (8 * queryCap) :=
    Same.of_sameOutside hs fun i hi hq ↦ merkleAway h (hsN _ hq) (NativeRustcVm.inRange_add hi (by native_decide))
  have hrs := rowsAt_move (show RowsAt st1.data.dmem (loc m0 96) a (merkleA m0) rws from hd ▸ ho.rows)
    (fun i hi u hw ↦ copy_bytes hb hw (by rw [NativeRustcVm.length_wordBytes]; omega)) hsa hsm
  exact cont _ rfl ⟨hf2, hr1.keep hregs, hpay, hV, hL, hrs, ht⟩

end

end NativeRustcVmArm.Whir.NextLevel
