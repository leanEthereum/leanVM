module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Scale

/-! Read a word's equality weight, infer the first window's bounds, and scale it. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside Apart InRange NoWrap
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript hiding rowsBytes
open NativeRustcVm (Region EWAt EWsAt SameOutside Apart WordAt)
open NativeRustcVm.Data (windowWords)
open NativeVm.Model NativeVm.Math.Keccak

set_option linter.concreteInstances false

@[expose] public section

structure EntryRegs (m d : MachineData) (v : Nat) : Prop where
  rax : reg d .rax = wnat v
  r14 : reg d .r14 = inputWeightsA m
  r12 : reg d .r12 = slotsA m

structure WordScale (m d : MachineData) (v : Nat) (value : EW) : Prop where
  body : Body m d
  index : frameWord m d 120 (wnat v)
  rbx : reg d .rbx = wnat (64 * v)
  slots : reg d .r12 = slotsA m
  valueAt : EWAt d.dmem (off (fbA m) 152) value

structure TurnWords [Labels] (m d : MachineData) (v : Nat) (value : EW) : Prop where
  index : frameWord m d 120 (wnat v)
  next : frameWord m d 208 (wnat (v + 1))
  table : frameWord m d 200 (tableA v)
  wordScale : EWAt d.dmem (off (fbA m) 152) value

end

private theorem shl6 : ∀ v < 27, BinOp.apply .shl .W64 (wnat v) 6#64 = wnat (64 * v) := by native_decide

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m : MachineData}

/-- `b18`: multiply the selected input weight by gamma using pointers to both cubic operands. -/
private theorem word_scale (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} {gamma : EW} (hv : v < 27) (hpc : st.pc = Host.addrOf (k + b18Offset))
    (hb : Body m st.data) (hr : EntryRegs m st.data v) (hg : EWAt st.data.dmem (off (fbA m) 256) gamma) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b19Offset) ∧ WordScale m u.data v (gamma * rho.getD v 0) ∧
      SameOutside st.data.dmem u.data.dmem (StackChanged m [0, 128, 152, 160, 168]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m st.data F [] (fun _ ↦ 0) (Host.addrOf (k + b18Offset + b18.length)).toBitVec
  have hwf : E.WF := frame_only_wf h.stack hb.fr.kept
  have hm : Match E frameS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) e18 hwf (fun _ _ ↦ rfl) hpc hm fun t ht hpt ↦ ?_
  have hbt := hb.frameBlock (o' := 0) h.stack hwf ht (by native_decide) (by native_decide)
  have hst := frame_stack_writes (W := [0, 128]) hwf ht (by native_decide) (by native_decide)
  have hi : frameWord m t.data 120 (wnat v) := by
    have hx := wordAt_write ht (r := 0) (o := 128) (v := .reg .rax) rfl (by native_decide) (by native_decide)
    change frameWord m t.data 120 (reg st.data .rax) at hx
    rwa [hr.rax] at hx
  have hd : reg t.data .rdi = off (fbA m) 152 := ht.regs _ (.ptr 0 152) rfl
  have hl : reg t.data .rsi = off (fbA m) 256 := ht.regs _ (.ptr 0 256) rfl
  have hR : reg t.data .rdx = off (inputWeightsA m) (24 * v) :=
    (ht.regs _ (indexed24 (.reg .r14) (.reg .rax)) rfl).trans (indexed24_eval (E := E) hr.r14 hr.rax)
  have ha : Apart (rhoR m).addr (rhoR m).size (stackBelow m N) (N + 8) :=
    (Areas.stack_read h.areas (show rhoR m ∈ reads a inst m from by simp [ewsRegion, wordCount])).symm
  have hg' := keep_local_ew h (stack_changed hst) (by native_decide) (o := 248) (by native_decide) (by native_decide) hg
  have hw' : EWAt t.data.dmem (off (inputWeightsA m) (24 * v)) (rho.getD v 0) :=
    ewsAt_getD (weights_kept h hbt) (by rw [h.inputSize, wordCount]; exact hv)
  refine (mul_into h hmul hpt hbt (left := gamma) (right := rho.getD v 0)
    (by native_decide) (by native_decide) (W := [152, 160, 168]) (by native_decide) hd
    (by rw [hl]; exact mul_local h hbt (by native_decide) (by native_decide))
    (by rw [hR]; exact mul_external h hbt (weights_ok h) ha (o := 24 * v) (by change 24 * v + 24 ≤ 24 * 27; omega))
    (by rw [hl]; exact hg') (by rw [hR]; exact hw')).mono fun u ⟨hu, hbu, hval, hs, hsv⟩ ↦ ?_
  have eB : reg t.data .rbx = wnat (64 * v) := (ht.regs _ (.bin .shl .W64 (.reg .rax) (.lit 6)) rfl).trans
    ((congrArg (fun x ↦ BinOp.apply .shl .W64 x 6#64) hr.rax).trans (shl6 v hv))
  have hchg : SameOutside st.data.dmem u.data.dmem (StackChanged m [0, 128, 152, 160, 168]) :=
    (stack_widen hst (by native_decide)).trans' (stack_widen hs (by native_decide))
  exact ⟨by simpa only [Nat.add_assoc, b18_next] using hu,
    ⟨hbu, keep_word h (stack_changed hs) (by native_decide) (by native_decide) (by native_decide) hi, (hsv.1 .rbx rfl).trans eB,
      (hsv.1 .r12 rfl).trans ((ht.regs .r12 (.reg .r12) rfl).trans hr.r12), hval⟩,
    hchg, kept_trans (ht.kept hwf) hsv.2⟩

private theorem bounds (hp : Placed code k) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} (hv : v < 27) (hpc : st.pc = Host.addrOf (k + b19Offset)) (hb : Body m st.data)
    (hbx : reg st.data .rbx = wnat (64 * v)) (h12 : reg st.data .r12 = slotsA m) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b21Offset) ∧ Body m u.data ∧ u.data.dmem = st.data.dmem ∧
      reg u.data .rax = wnat (firstWindow v).fromBit ∧ reg u.data .rbx = wnat (firstWindow v).len ∧
      reg u.data .rdx = wnat (64 * v) ∧ reg u.data .r12 = slotsA m) st := by
  let E := frameEnv m st.data F [(tableA v, 64)] (fun _ ↦ 0) 0
  have hwf : E.WF := wf_table h hb hv
  have hm : Match E table19 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
      change reg st.data .rbx + (Labels.label tableLabel).toBitVec = _
      rw [hbx]
      change wnat (64 * v) + inputWindowsRegion.addr = tableA v + 0#64
      rw [BitVec.add_zero, BitVec.add_comm], trivial⟩
  have hfrom : E.load 1 8 8 = wnat (firstWindow v).fromBit :=
    (load_of_wordAt (table_word (j := 1) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  have hlen : E.load 1 16 8 = wnat (firstWindow v).len :=
    (load_of_wordAt (table_word (j := 2) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  have hsum : wnat (firstWindow v).len + wnat (firstWindow v).fromBit =
      wnat ((firstWindow v).fromBit + (firstWindow v).len) := by rw [add_ofNat', Nat.add_comm]
  have hle := (wnd_fit v hv).1.2.2.1
  have hn := toNat_ofNat_lt (n := (firstWindow v).fromBit + (firstWindow v).len) (by omega)
  have hnf := toNat_ofNat_lt (n := (firstWindow v).fromBit) (by omega)
  have hfalse : decide ((wnat ((firstWindow v).fromBit + (firstWindow v).len)).toNat < (wnat (firstWindow v).fromBit).toNat) = false := by
    rw [hn, hnf]; exact decide_eq_false (by omega)
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) e19 hwf nofun hpc hm fun t ht hpt ↦ ?_
  have htB := hb.frameBlock (o' := 8) h.stack hwf ht (by native_decide) (by native_decide)
  have hd : t.data.dmem = st.data.dmem := ht.dmem_eq hwf rfl
  have hpt' : t.pc = Host.addrOf (k + b20Offset) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hfrom, hlen, hsum,
      BitVec.ult, hfalse, Bool.false_eq_true, ite_false, Nat.add_assoc, b19_next] at hpt
    exact hpt
  have htc : reg t.data .rcx = wnat ((firstWindow v).fromBit + (firstWindow v).len) := by
    change t.data.regs.get64 .rcx = _
    rw [ht.regs .rcx (.bin .add .W64 (.load 1 16 8) (.load 1 8 8)) rfl]
    change E.load 1 16 8 + E.load 1 8 8 = _
    rw [hlen, hfrom, hsum]
  let T := frameEnv m t.data F [] (fun _ ↦ 0) 0
  have htW : T.WF := frame_only_wf h.stack htB.fr.kept
  have htM : Match T frameS t.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨htB.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b20_in_code (by simp [b20]) hp) e20 htW nofun hpt' htM fun u hu hpu ↦ .done _ ?_
  have hskip : (!(decide ((wnat ((firstWindow v).fromBit + (firstWindow v).len)).toNat < 64)) &&
      !(wnat ((firstWindow v).fromBit + (firstWindow v).len) == 64#64)) = false := by
    rw [hn, beq_ofNat (by omega) (by native_decide)]
    by_cases h : (firstWindow v).fromBit + (firstWindow v).len = 64
    · simp [h]
    · have hlt : (firstWindow v).fromBit + (firstWindow v).len < 64 := by omega
      simp [hlt]
  have hpu' : u.pc = Host.addrOf (k + b21Offset) := by
    have htcc : T.regs .rcx = _ := htc
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, htcc, BitVec.ult,
      show (64#64).toNat = 64 from rfl, hskip, Bool.false_eq_true, ite_false, Nat.add_assoc, b20_next] at hpu
    exact hpu
  exact ⟨hpu', htB.frameBlock (o' := 8) h.stack htW hu (by native_decide) (by native_decide), (hu.dmem_eq htW rfl).trans hd,
    (hu.regs .rax (.reg .rax) rfl).trans ((ht.regs .rax (.load 1 8 8) rfl).trans hfrom),
    (hu.regs .rbx (.reg .rbx) rfl).trans ((ht.regs .rbx (.load 1 16 8) rfl).trans hlen),
    (hu.regs .rdx (.reg .rdx) rfl).trans ((ht.regs .rdx (.reg .rbx) rfl).trans hbx),
    (hu.regs .r12 (.reg .r12) rfl).trans ((ht.regs .r12 (.reg .r12) rfl).trans h12)⟩

/-- Scale the first window and save the table record and the index of the next word. -/
public theorem first_scale (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} {gamma : EW} {xs : Array EW} (hv : v < 27) (hpc : st.pc = Host.addrOf (k + b18Offset))
    (hb : Body m st.data) (hr : EntryRegs m st.data v) (hg : EWAt st.data.dmem (off (fbA m) 256) gamma)
    (hx : EWsAt st.data.dmem (slotsA m) xs.toList) (hxs : xs.size = 64) (hc : frameWord m st.data 48 (committedA m)) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b22Offset) ∧
      Scaled false m u.data (firstWindow v) (scale gamma rho xs v (firstWindow v)) ∧
      TurnWords m u.data v (gamma * rho.getD v 0) ∧
      SameOutside st.data.dmem u.data.dmem (StackChanged m temporaries) ∧ Kept st.data.dmem u.data.dmem) st := by
  refine (word_scale hp hmul h hv hpc hb hr hg).bind fun u ⟨hpu, hu, hs, hk⟩ ↦ ?_
  refine (bounds hp h hv hpu hu.body hu.rbx hu.slots).bind fun w ⟨hpw, hbw, hd, hfrom, hlen, hdx, h12⟩ ↦ ?_
  let E := frameEnv m w.data F [(tableA v, 64)] (fun _ ↦ 0) (Host.addrOf (k + b21Offset + b21.length)).toBitVec
  have hwf : E.WF := wf_table h hbw hv
  have hm : Match E table21 w.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbw.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
      change inputWindowsRegion.addr + reg w.data .rdx = tableA v + 0#64
      rw [hdx, BitVec.add_zero], trivial⟩
  have hix : frameWord m w.data 120 (wnat v) := by
    simpa only [frameWord, hd] using hu.index
  have hslots : E.load 1 0 8 = wnat (firstWindow v).slot := by
    have h0 := table_word (j := 0) (windows_kept h hbw) hv (by simp [windowWords])
    change WordAt w.data.dmem (off (tableA v) 0) (firstWindow v).slot.toUInt64 at h0
    exact (load_ofMachine (r := 1) (o := 0) (b := tableA v) rfl h0).trans rfl
  have hst0 : SameOutside st.data.dmem w.data.dmem (StackChanged m temporaries) := by
    rw [hd]; exact stack_widen hs (by native_decide)
  have hc' := keep_fixed h (stack_changed hst0) (by native_decide) (by native_decide) hc
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) e21 hwf (fun _ _ ↦ rfl) hpw hm fun t ht hpt ↦ ?_
  have hbt := hbw.frameBlock (o' := 0) h.stack hwf ht (by native_decide) (by native_decide)
  have htS := frame_stack_writes (W := [0, 208, 216]) hwf ht (by native_decide) (by native_decide)
  have hst := hst0.trans' (stack_widen htS (by native_decide))
  have hslot := (wnd_fit v hv).1.1
  have hd' : reg t.data .rdi = off (fbA m) 24 := ht.regs _ (.ptr 0 24) rfl
  have hl : reg t.data .rsi = off (fbA m) 152 := ht.regs _ (.ptr 0 152) rfl
  have hR : reg t.data .rdx = off (slotsA m) (24 * (firstWindow v).slot) :=
    (ht.regs _ (indexed24 (.reg .r12) (.load 1 0 8)) rfl).trans (indexed24_eval (E := E) h12 hslots)
  have ht14 : reg t.data .r14 = cell m (firstWindow v).fromBit :=
    (ht.regs _ (indexed24 (.load 0 56 8) (.reg .rax)) rfl).trans (indexed24_eval (E := E) (load_frame hc') hfrom)
  have htix := keep_word h (stack_changed htS) (by native_decide) (by native_decide) (by native_decide) hix
  have eqNext : (Sym.bin .add .W64 (.load 0 128 8) (.lit 1)).eval E = wnat (v + 1) := by
    change E.load 0 128 8 + 1#64 = _
    rw [load_frame hix, add_ofNat']
  have hn : frameWord m t.data 208 (wnat (v + 1)) := by
    have hh := wordAt_write ht (r := 0) (o := 216) (v := .bin .add .W64 (.load 0 128 8) (.lit 1)) rfl (by native_decide) (by native_decide)
    rwa [eqNext] at hh
  have eqTable : (Sym.bin .add .W64 (.label tableLabel) (.reg .rdx)).eval E = tableA v := by
    change inputWindowsRegion.addr + reg w.data .rdx = _
    rw [hdx]
  have htab : frameWord m t.data 200 (tableA v) := by
    have hh := wordAt_write ht (r := 0) (o := 208) (v := .bin .add .W64 (.label tableLabel) (.reg .rdx)) rfl (by native_decide) (by native_decide)
    rwa [eqTable] at hh
  have hxt := keep_slots h (stack_changed hst) hxs hx
  have hval : EWAt t.data.dmem (off (slotsA m) (24 * (firstWindow v).slot)) (xs.getD (firstWindow v).slot 0) :=
    ewsAt_getD hxt (by rw [hxs]; exact hslot)
  have hgam0 : EWAt w.data.dmem (off (fbA m) 152) (gamma * rho.getD v 0) := hd.symm ▸ hu.valueAt
  have hgam := keep_local_ew h (stack_changed htS) (by native_decide) (o := 144) (by native_decide) (by native_decide) hgam0
  have hbit : E.load 1 24 8 = wnat (firstWindow v).toBit :=
    (load_of_wordAt (table_word (j := 3) (windows_kept h hbw) hv (by simp [windowWords]))).trans rfl
  have ht15 : reg t.data .r15 = wnat (firstWindow v).toBit := (ht.regs _ (.load 1 24 8) rfl).trans hbit
  have hApart := Areas.apart_stack h.areas (show eqR m ∈ openWrites m from
    by simp [openWrites, ewsRegion, NativeVm.Math.Keccak.qkeccakSlotBits_eq])
  have hlenSlot : 24 * (firstWindow v).slot + 24 ≤ 1536 := by omega
  refine (mul_into h hmul hpt hbt (left := gamma * rho.getD v 0) (right := xs.getD (firstWindow v).slot 0)
    (by native_decide) (by native_decide) (W := [24, 32, 40]) (by native_decide) hd'
    (by rw [hl]; exact mul_local h hbt (by native_decide) (by native_decide))
    (by rw [hR]; exact mul_external h hbt (slots_ok h) hApart hlenSlot)
    (by rw [hl]; exact hgam) (by rw [hR]; exact hval)).mono fun z ⟨hpz, hbz, hprod, hz, hsv⟩ ↦ ?_
  have hsAll := hst.trans' (stack_widen hz (by native_decide))
  have hcomm := keep_fixed h (stack_changed hsAll) (by native_decide) (by native_decide) hc
  have hz' := stack_changed hz
  have hdK : Kept u.data.dmem w.data.dmem := by rw [hd]; exact fun _ hh ↦ hh
  exact ⟨by simpa only [Nat.add_assoc, b21_next] using hpz,
    ⟨hbz, hprod, (hsv.1 .r14 rfl).trans ht14, (hsv.1 .rbx rfl).trans ((ht.regs .rbx (.reg .rbx) rfl).trans hlen),
      fun _ ↦ (hsv.1 .r15 rfl).trans ht15, hcomm⟩,
    ⟨keep_word h hz' (by native_decide) (by native_decide) (by native_decide) htix,
      keep_word h hz' (by native_decide) (by native_decide) (by native_decide) hn,
      keep_word h hz' (by native_decide) (by native_decide) (by native_decide) htab,
      keep_local_ew h hz' (by native_decide) (o := 144) (by native_decide) (by native_decide) hgam⟩,
    hsAll, kept_trans hk (kept_trans hdK (kept_trans (ht.kept hwf) hsv.2))⟩

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
