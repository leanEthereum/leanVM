module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Scale
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Inner

/-! # The optional second input window

`b30` skips straight to the next word unless the table has a second window. The
second window starts at cell zero; its scale and bit count are loaded before the
inner loop, and `b35` jumps to the next word after that loop.
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off off_zero)
open NativeRustcVm (SameOutside Region EWsAt WordAt)
open NativeRustcVm.Data (windowWords)
open NativeVm.Model NativeVm.Math.Keccak

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData} {x : OpenData}

private theorem return_to_words (hp : Placed code k) : Labels.label label_16 = Host.addrOf (k + b22Offset) :=
  label_of_infix hp b22_in_code rfl

omit [Host] in
private theorem frameWord_of_dmem {d d' : MachineData} {o : Nat} {v : BitVec 64}
    (he : d'.dmem = d.dmem) (h : frameWord m0 d o v) : frameWord m0 d' o v := by
  change WordAt d'.dmem _ _
  rw [he]
  exact h

private theorem setup_second (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m0)
    {st : MachineState} {v : Nat} (hv : v < 21) (htwo : twoWindows v = true)
    (hpc : st.pc = Host.addrOf (k + b31Offset)) (hb : Body m0 st.data)
    (ht : TurnWords m0 st.data v (x.gamma * rho.getD v 0))
    (hslot : frameWord m0 st.data 56 (slotsA m0)) (hcptr : frameWord m0 st.data 40 (committedA m0))
    (hxs : EWsAt st.data.dmem (slotsA m0) (x.slotWeights inst).toList) (hsize : (x.slotWeights inst).size = 64)
    (ha0 : reg st.data .rdi = (x.gamma * rho.getD v 0).c0.toBitVec)
    (ha1 : reg st.data .rsi = (x.gamma * rho.getD v 0).c1.toBitVec) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b33Offset) ∧
      CellSetup m0 u.data true (secondWindow v) (scale x.gamma rho (x.slotWeights inst) v (secondWindow v)) ∧
      SameOutside st.data.dmem u.data.dmem (StackChanged m0 [0, 24]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let w := secondWindow v
  let q := x.gamma * rho.getD v 0
  let z := (x.slotWeights inst).getD w.slot 0
  let ret := (Host.addrOf (k + b31Offset + b31.length)).toBitVec
  let E := frameEnv m0 st.data F [(tableA v, 64), (slotsA m0, 1024)] (fun _ ↦ 0) ret
  have hwf : E.WF := wf_scale h hb hv
  have hfit := (wnd_fit v hv).2 htwo
  obtain ⟨hsh, hilo, hihi⟩ := slot_load (m0 := m0) true hv (windows_kept h hb) hxs
    (by rw [hsize]; exact hfit.1) (ret := ret)
  have hm : Match E (scaleIn true) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial ⟨by
      change ((slotS 32).eval E).toNat < 1009
      have hshift : (slotS 32).eval E = wnat (16 * w.slot) := hsh
      have hslotN : w.slot < 64 := hfit.1
      rw [hshift, toNat_ofNat_lt (by omega)]
      omega, trivial⟩ ⟨by
      change E.load 0 152 8 = tableA v + BitVec.ofInt 64 0
      rw [load_frame ht.tablePtr, wint0, BitVec.add_zero], by
      change E.load 0 64 8 = slotsA m0 + BitVec.ofInt 64 0
      rw [load_frame hslot, wint0, BitVec.add_zero], trivial⟩
  have hlen : E.load 1 48 8 = wnat w.len :=
    (load_of_wordAt (table_word (j := 6) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  have hto : E.load 1 56 8 = wnat w.toBit :=
    (load_of_wordAt (table_word (j := 7) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  refine exec_at (infix_of b31_in_code (by simp [b31]) hp) exit31 hwf (fun _ _ ↦ rfl) hpc hm fun u hu hupc ↦ ?_
  obtain ⟨hmid, hfw, hws, hbx, hr15, hdx, hcx, hargs⟩ := ok31
  have hbu := hb.frameBlock h.stack hwf hu hmid (fun y hy ↦ ⟨(hfw y hy).1, (hfw y hy).2.trans (by decide)⟩)
  have hsu := frame_stack_writes hwf hu hws (by decide)
  have hbxto : reg u.data .rbx = wnat w.toBit := (hu.regs _ _ hbx).trans hto
  have hrlen : reg u.data .r15 = wnat w.len := (hu.regs _ _ hr15).trans hlen
  have hu0 : reg u.data .rdi = q.c0.toBitVec := (atoms_eq hu hargs (by simp)).trans ha0
  have hu1 : reg u.data .rsi = q.c1.toBitVec := (atoms_eq hu hargs (by simp)).trans ha1
  have huz0 : reg u.data .rdx = z.c0.toBitVec := (hu.regs _ _ hdx).trans hilo
  have huz1 : reg u.data .rcx = z.c1.toBitVec := (hu.regs _ _ hcx).trans hihi
  have hprod : EW.mul (ewArg (reg u.data .rdi) (reg u.data .rsi))
      (ewArg (reg u.data .rdx) (reg u.data .rcx)) = scale x.gamma rho (x.slotWeights inst) v w := by
    rw [hu0, hu1, huz0, huz1]
    simp only [ewArg, UInt64.ofBitVec_toBitVec]
    rfl
  refine call_then hupc hmul (hbu.callStack h.stack (by decide)) fun u' hu'pc hsp ⟨hlo, hhi, hsu', hsv⟩ ↦ ?_
  change reg u'.data .rax = (EW.mul (ewArg (reg u.data .rdi) (reg u.data .rsi))
    (ewArg (reg u.data .rdx) (reg u.data .rcx))).c0.toBitVec at hlo
  change reg u'.data .rdx = (EW.mul (ewArg (reg u.data .rdi) (reg u.data .rsi))
    (ewArg (reg u.data .rdx) (reg u.data .rcx))).c1.toBitVec at hhi
  rw [hprod] at hlo hhi
  have hbu' := call_body h hbu hsv hsp hsu'
  have hstack : SameOutside st.data.dmem u'.data.dmem (StackChanged m0 [0]) :=
    hsu.trans' (call_stack_writes h hbu hsu')
  have hcptr' := keep_word h (hstack.mono fun _ ↦ Or.inr) (by decide) (by decide) (by decide) hcptr
  have hpc' : u'.pc = Host.addrOf (k + b32Offset) := by simpa only [Nat.add_assoc, b31_next] using hu'pc
  have hcount := (hsv.1 .rbx rfl).trans hbxto
  have hlen' : reg u'.data .r15 = wnat w.len := (hsv.1 .r15 rfl).trans hrlen
  let U := frameEnv m0 u'.data F [] (fun _ ↦ 0) 0
  have hwU : U.WF := frame_only_wf h.stack hbu'.fr.kept
  have hmU : Match U frameS u'.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hbu'.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b32_in_code (by simp [b32]) hp) exit32 hwU nofun hpc' hmU fun u'' hu'' hu''pc ↦ ?_
  obtain ⟨hmid', hfw', hws', hlow, hptr, hhigh, hcnt, hend⟩ := ok32
  have hbody := hbu'.frameBlock h.stack hwU hu'' hmid' (fun y hy ↦ ⟨(hfw' y hy).1, (hfw' y hy).2.trans (by decide)⟩)
  have hpc'' : u''.pc = Host.addrOf (k + b33Offset) := by simpa only [PcOk, Nat.add_assoc, b32_next] using hu''pc
  have hfrom : w.fromBit = 0 := second_from v hv htwo
  have hcell : reg u''.data .r13 = off (committedA m0) (16 * w.fromBit) := by
    rw [hfrom, Nat.mul_zero, off_zero]
    exact (hu''.regs _ _ hptr).trans (load_frame hcptr')
  have hend' : reg u''.data .rbx = off (committedA m0) (16 * (w.fromBit + w.len)) := by
    have he : reg u''.data .rbx = U.load 0 48 8 + (shift4 (.reg .r15)).eval U := hu''.regs _ _ hend
    have hshift : (shift4 (.reg .r15)).eval U = wnat (16 * w.len) := shl_nat U (x := .reg .r15) hlen' 4 (by decide)
    rw [he, load_frame hcptr', hshift, hfrom, Nat.zero_add]
  refine .done _ ⟨hpc'', ⟨hbody, frame_written hu'' (by decide) hlow hlo, hcell,
    (hu''.regs _ _ hhigh).trans hhi, (hu''.regs _ _ hcnt).trans hcount, hend'⟩, ?_,
    kept_trans (hu.kept hwf) (kept_trans hsv.2 (hu''.kept hwU))⟩
  have hs : SameOutside u'.data.dmem u''.data.dmem (StackChanged m0 [24]) := frame_stack_writes hwU hu'' hws' (by decide)
  exact (hstack.mono fun _ hq ↦ hq.elim (fun ⟨o, ho, hp⟩ ↦ Or.inl ⟨o, by simp_all, hp⟩) Or.inr).trans'
    (hs.mono fun _ hq ↦ hq.elim (fun ⟨o, ho, hp⟩ ↦ Or.inl ⟨o, by simp_all, hp⟩) Or.inr)

private theorem second_jump (hp : Placed code k) (h : StackOk m0 N) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b35Offset)) (hb : Body m0 st.data) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b22Offset) ∧ Body m0 u.data ∧ u.data.dmem = st.data.dmem) st := by
  let E := frameEnv m0 st.data F [] (fun _ ↦ 0) 0
  have hwf : E.WF := frame_only_wf h hb.fr.kept
  have hm : Match E frameS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b35_in_code (by simp [b35]) hp) exit35 hwf nofun hpc hm fun u hu hupc ↦ ?_
  obtain ⟨hmid, hmem⟩ := ok35
  exact .done _ ⟨hupc.trans (return_to_words hp), hb.frameBlock h hwf hu hmid (by rw [hmem]; simp),
    hu.dmem_eq hwf hmem⟩

/-- Skip an absent second window; otherwise apply it to the committed row and return to the outer loop. -/
theorem second_run (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m0)
    {st : MachineState} {v : Nat} (hv : v < 21) (hpc : st.pc = Host.addrOf (k + b30Offset))
    (hb : Body m0 st.data) (ht : TurnWords m0 st.data v (x.gamma * rho.getD v 0))
    (hslot : frameWord m0 st.data 56 (slotsA m0)) (hcommitted : frameWord m0 st.data 40 (committedA m0))
    (hslots : EWsAt st.data.dmem (slotsA m0) (x.slotWeights inst).toList) (hslots_size : (x.slotWeights inst).size = 64)
    {row : Array EW} (hrow : EWsAt st.data.dmem (committedA m0) row.toList) (hrow_size : row.size = 64) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b22Offset) ∧ Body m0 u.data ∧
      frameWord m0 u.data 168 (wnat (v + 1)) ∧
      EWsAt u.data.dmem (committedA m0)
        (if twoWindows v then advance x.gamma rho (x.slotWeights inst) row v (secondWindow v) else row).toList ∧
      SameOutside st.data.dmem u.data.dmem (Changed m0 temporaries) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m0 st.data F [] (fun _ ↦ 0) 0
  have hwf : E.WF := frame_only_wf h.stack hb.fr.kept
  have hm : Match E frameS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have htest : secondCond.eval E = !(twoWindows v) := by
    have hidx : E.load 0 32 8 = wnat v := load_frame ht.idx
    simp only [secondCond, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Sym.eval, hidx, BitVec.ult]
    exact second_test v hv
  refine exec_at (infix_of b30_in_code (by simp [b30]) hp) exit30 hwf nofun hpc hm fun u hu hupc ↦ ?_
  obtain ⟨hmid, hmem, hdi, hsi⟩ := ok30
  have hdu : u.data.dmem = st.data.dmem := hu.dmem_eq hwf hmem
  have hbu := hb.frameBlock h.stack hwf hu hmid (by rw [hmem]; simp)
  have hrowu : EWsAt u.data.dmem (committedA m0) row.toList := hdu.symm ▸ hrow
  by_cases htwo : twoWindows v = true
  · have hpcu : u.pc = Host.addrOf (k + b31Offset) := by
      simpa only [PcOk, htest, htwo, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_assoc, b30_next] using hupc
    have htu : TurnWords m0 u.data v (x.gamma * rho.getD v 0) := by
      exact ⟨frameWord_of_dmem hdu ht.idx, frameWord_of_dmem hdu ht.next, frameWord_of_dmem hdu ht.tablePtr,
        frameWord_of_dmem hdu ht.qlo, frameWord_of_dmem hdu ht.qhi⟩
    have harg0 : reg u.data .rdi = (x.gamma * rho.getD v 0).c0.toBitVec := (hu.regs _ _ hdi).trans (load_frame ht.qlo)
    have harg1 : reg u.data .rsi = (x.gamma * rho.getD v 0).c1.toBitVec := (hu.regs _ _ hsi).trans (load_frame ht.qhi)
    refine (setup_second hp hmul h hv htwo hpcu hbu htu (frameWord_of_dmem hdu hslot)
      (frameWord_of_dmem hdu hcommitted) (hdu.symm ▸ hslots) hslots_size harg0 harg1).bind
      fun u' ⟨hpc', hcell, hstack, hk⟩ ↦ ?_
    have hrow' := keep_row h (by decide) hstack hrow_size hrowu
    have helems : ElemsAt u'.data.dmem (committedA m0) (row.getD · 0) 64 :=
      fun i hi ↦ ewsAt_getD hrow' (by rwa [hrow_size])
    let w := secondWindow v
    let factor := scale x.gamma rho (x.slotWeights inst) v w
    obtain ⟨_, hlen, hfrom, hto⟩ := (wnd_fit v hv).2 htwo
    refine (inner_run hp hmul h true row w.fromBit w.toBit w.len factor hrow_size hlen hfrom hto hpc'
      hcell.body hcell.lo hcell.cell hcell.hi hcell.count hcell.endPtr helems).bind
      fun u'' ⟨hpc'', hb'', hr, hchange, hkept⟩ ↦ ?_
    have hsum : SameOutside st.data.dmem u''.data.dmem (Changed m0 [0, 24]) := by
      apply (SameOutside.of_eq hdu _).trans'
      exact (hstack.mono fun _ ↦ Or.inr).trans' (hchange.mono fun p hp ↦
        hp.elim Or.inl fun hs ↦ Or.inr (hs.elim (fun ⟨j, hj, hjp⟩ ↦ Or.inl ⟨j, by simp_all, hjp⟩) Or.inr))
    have hnext := keep_word h hsum (by decide) (by decide) (by decide) ht.next
    have hresult : EWsAt u''.data.dmem (committedA m0) (advance x.gamma rho (x.slotWeights inst) row v w).toList := by
      apply ElemsAt.ewsAt
      intro i hi
      rw [Array.length_toList, advance_size, hrow_size] at hi
      change NativeRustcVm.EWAt u''.data.dmem (off (committedA m0) (16 * i))
        ((advance x.gamma rho (x.slotWeights inst) row v w).toList.getD i 0)
      rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
      exact hr i hi
    refine (second_jump hp h.stack hpc'' hb'').mono fun u₃ ⟨hpc₃, hb₃, hd₃⟩ ↦ ?_
    exact ⟨hpc₃, hb₃, frameWord_of_dmem hd₃ hnext, by simpa only [htwo, ite_true, hd₃] using hresult,
      hd₃.symm ▸ widen hsum (by decide), hd₃.symm ▸ kept_trans (hu.kept hwf) (kept_trans hk hkept)⟩
  · have hno : twoWindows v = false := Bool.eq_false_iff.mpr htwo
    have hpcu : u.pc = Host.addrOf (k + b22Offset) := by
      simpa only [PcOk, htest, hno, Bool.not_false, ite_true, return_to_words hp] using hupc
    exact .done _ ⟨hpcu, hbu, frameWord_of_dmem hdu ht.next, by simpa only [hno, Bool.false_eq_true, ite_false] using hrowu,
      SameOutside.of_eq hdu _, hu.kept hwf⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
