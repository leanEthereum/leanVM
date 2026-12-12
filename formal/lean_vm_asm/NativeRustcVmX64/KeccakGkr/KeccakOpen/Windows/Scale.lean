module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.First

/-! # Multiply by a slot weight and initialize the corresponding bit loop -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off off_off off_zero off_add SameOutside.mono)
open NativeRustcVm (SameOutside ewAt_iff EWsAt WordAt)
open NativeRustcVm.Data (windowWords)
open NativeVm.Model LeanVM.Protocol.Verifier

@[expose] public section

abbrev selectedWindow (second : Bool) (v : Nat) : Window := if second then secondWindow v else firstWindow v

structure CellSetup (m0 d : MachineData) (second : Bool) (w : Window) (factor : EW) : Prop where
  body : Body m0 d
  lo : frameWord m0 d 16 factor.c0.toBitVec
  cell : reg d (cellReg second) = off (committedA m0) (16 * w.fromBit)
  hi : reg d (highReg second) = factor.c1.toBitVec
  count : reg d .rcx = wnat w.toBit
  endPtr : reg d .rbx = off (committedA m0) (16 * (w.fromBit + w.len))

structure TurnWords [Labels] (m0 d : MachineData) (v : Nat) (q : EW) : Prop where
  idx : frameWord m0 d 24 (wnat v)
  next : frameWord m0 d 168 (wnat (v + 1))
  tablePtr : frameWord m0 d 144 (tableA v)
  qlo : frameWord m0 d 160 q.c0.toBitVec
  qhi : frameWord m0 d 152 q.c1.toBitVec

end

public section

theorem frame_written {m0 d d' : MachineData} [Labels] {S : SState} {rs : List (BitVec 64 × Nat)}
    {ret t : BitVec 64} {o : Nat} {e : Sym}
    (hm : Match (frameEnv m0 d F rs (fun _ ↦ 0) ret) S d') (ho : o + 16 ≤ 280)
    (hw : word S 0 (o + 8) e) (he : e.eval (frameEnv m0 d F rs (fun _ ↦ 0) ret) = t) : frameWord m0 d' o t := by
  have hw' := wordAt_write hm (r := 0) (o := o+8) rfl (by omega) hw
  rw [he] at hw'
  exact hw'

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {inst rho : Array EW}
  {first claim : KeccakClaimW} {m0 : MachineData} {x : OpenData}

theorem slot_load (second : Bool) {st : MachineState} {v : Nat} (hv : v < 21)
    (ht : InputWindowsAt st.data) {xs : Array EW} (hxs : EWsAt st.data.dmem (slotsA m0) xs.toList)
    (hs : (selectedWindow second v).slot < xs.size) {ret : BitVec 64} :
    let E := frameEnv m0 st.data F [(tableA v, 64), (slotsA m0, 1024)] (fun _ ↦ 0) ret
    let w := selectedWindow second v
    let idx := slotS (if second then 32 else 0)
    idx.eval E = wnat (16 * w.slot) ∧
      (Sym.loadx 2 0 idx 8).eval E = (xs.getD w.slot 0).c0.toBitVec ∧
      (Sym.loadx 2 8 idx 8).eval E = (xs.getD w.slot 0).c1.toBitVec := by
  dsimp only
  let E := frameEnv m0 st.data F [(tableA v, 64), (slotsA m0, 1024)] (fun _ ↦ 0) ret
  let w := selectedWindow second v
  have hnum : E.load 1 (if second then 32 else 0) 8 = wnat w.slot := by
    cases second
    · have h' := table_word (j := 0) ht hv (by simp [windowWords])
      have h'' : WordAt E.mem0 (E.base 1 + wnat 0) (firstWindow v).slot.toUInt64 := h'
      exact (load_of_wordAt h'').trans rfl
    · have h' := table_word (j := 4) ht hv (by simp [windowWords])
      have h'' : WordAt E.mem0 (E.base 1 + wnat 32) (secondWindow v).slot.toUInt64 := h'
      exact (load_of_wordAt h'').trans rfl
  have he : (slotS (if second then 32 else 0)).eval E = wnat (16 * w.slot) :=
    shl_nat E (x := .load 1 (if second then 32 else 0) 8) hnum 4 (by decide)
  obtain ⟨hl, hh⟩ := ewAt_iff.mp (ewsAt_getD hxs hs)
  have heN : (wnat (16 * w.slot)).toNat = 16 * w.slot := by
    -- The table never addresses a slot outside the fixed kernel.
    have hb : w.slot < 64 := by
      cases second
      · exact (wnd_fit v hv).1.1
      · have hb' : (secondWindow v).slot < 64 := (show ∀ v < 21, (secondWindow v).slot < 64 from by decide +kernel) v hv
        exact hb'
    exact toNat_ofNat_lt (by omega)
  refine ⟨he, ?_, ?_⟩
  · change E.load 2 (0 + ((slotS (if second then 32 else 0)).eval E).toNat) 8 = _
    rw [he, heN, Nat.zero_add]
    exact load_of_wordAt hl
  · change E.load 2 (8 + ((slotS (if second then 32 else 0)).eval E).toNat) 8 = _
    rw [he, heN, Nat.add_comm]
    apply load_of_wordAt
    change WordAt st.data.dmem (off (slotsA m0) (16 * w.slot + 8)) _
    rw [← off_add]
    exact hh

/-- The first window's factor and the words used at the outer loop's next turn. -/
theorem setup_first (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m0)
    {st : MachineState} {v : Nat} (hv : v < 21) (hpc : st.pc = Host.addrOf (k + b26Offset))
    (hI : FirstBounds m0 st.data x.gamma rho v)
    (hslot : frameWord m0 st.data 56 (slotsA m0)) (hcptr : frameWord m0 st.data 40 (committedA m0))
    (hxs : EWsAt st.data.dmem (slotsA m0) (x.slotWeights inst).toList) (hsize : (x.slotWeights inst).size = 64) :
    WinRun (fun st' ↦ st'.pc = Host.addrOf (k + b28Offset) ∧
      CellSetup m0 st'.data false (firstWindow v) (scale x.gamma rho (x.slotWeights inst) v (firstWindow v)) ∧
      TurnWords m0 st'.data v (x.gamma * rho.getD v 0) ∧
      SameOutside st.data.dmem st'.data.dmem (StackChanged m0 [0, 24, 152, 160, 168, 176]) ∧
      Kept st.data.dmem st'.data.dmem) st := by
  let w := firstWindow v
  let q := x.gamma * rho.getD v 0
  let z := (x.slotWeights inst).getD w.slot 0
  let E := frameEnv m0 st.data F [(tableA v, 64), (slotsA m0, 1024)] (fun _ ↦ 0)
    (Host.addrOf (k + b26Offset + b26.length)).toBitVec
  have hE : E.WF := wf_scale h hI.body hv
  have hS := (wnd_fit v hv).1.1
  obtain ⟨hsh, hlo, hhi⟩ := slot_load (m0 := m0) false hv (windows_kept h hI.body) hxs (by rw [hsize]; exact hS)
    (ret := (Host.addrOf (k + b26Offset + b26.length)).toBitVec)
  have ht : rowS.eval E = tableA v := by
    change reg st.data .rbx + reg st.data .r15 = _
    rw [hI.rbx, hI.r15]
  have hm : Match E (scaleIn false) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.body.fr.rsp_eval, trivial⟩ trivial ⟨by
      change ((slotS 0).eval E).toNat < 1009
      have hsh' : (slotS 0).eval E = wnat (16 * w.slot) := hsh
      rw [hsh', toNat_ofNat_lt (by change 16 * (firstWindow v).slot < 2 ^ 64; omega)]
      change 16 * (firstWindow v).slot < 1009
      omega, trivial⟩ ⟨by
      change rowS.eval E = tableA v + BitVec.ofInt 64 0
      rw [ht, wint0, BitVec.add_zero], by
      change E.load 0 64 8 = slotsA m0 + BitVec.ofInt 64 0
      rw [load_frame hslot, wint0, BitVec.add_zero], trivial⟩
  refine exec_at (infix_of b26_in_code (by simp [b26]) hp) exit26 hE (fun _ _ ↦ rfl) hpc hm fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hm26, hfw, hws, htable, hqhi, hqlo, hnext, hbx, hr14, hdi, hsi, hdx, hcx⟩ := ok26
  have hb1 := hI.body.frameBlock h.stack hE hm1 hm26 (fun w hw ↦ ⟨(hfw w hw).1, (hfw w hw).2.trans (by decide)⟩)
  have hs1 := frame_stack_writes hE hm1 hws (by decide)
  have hs1' : SameOutside st.data.dmem st1.data.dmem (Changed m0 [0, 152, 160, 168, 176]) := hs1.mono fun _ ↦ Or.inr
  have ht1 : TurnWords m0 st1.data v q :=
    ⟨keep_word h hs1' (by decide) (by decide) (by decide) hI.idx,
      frame_written hm1 (by decide) hnext (by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, load_frame hI.idx, add_ofNat']),
      frame_written hm1 (by decide) htable ht,
      frame_written hm1 (by decide) hqlo hI.rsi, frame_written hm1 (by decide) hqhi hI.r8⟩
  have hB : reg st1.data .rbx = wnat w.len := (hm1.regs _ _ hbx).trans hI.rdx
  have h14 : reg st1.data .r14 = off (committedA m0) (16 * w.fromBit) := by
    rw [show reg st1.data .r14 = _ from hm1.regs _ _ hr14]
    change E.load 0 48 8 + (shift4 (.reg .r14)).eval E = _
    have hs : (shift4 (.reg .r14)).eval E = wnat (16 * w.fromBit) := shl_nat E (x := .reg .r14) hI.r14 4 (by decide)
    rw [load_frame hcptr, hs]
  have ha0 : reg st1.data .rdi = q.c0.toBitVec := (hm1.regs _ _ hdi).trans hI.rsi
  have ha1 : reg st1.data .rsi = q.c1.toBitVec := (hm1.regs _ _ hsi).trans hI.r8
  have hz0 : reg st1.data .rdx = z.c0.toBitVec := (hm1.regs _ _ hdx).trans hlo
  have hz1 : reg st1.data .rcx = z.c1.toBitVec := (hm1.regs _ _ hcx).trans hhi
  refine call_then hp1 hmul (hb1.callStack h.stack (by decide)) fun st2 hp2 hsp2 ⟨hlo, hhi, hs2, hsv⟩ ↦ ?_
  rw [ha0, ha1, hz0, hz1, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec,
    UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hlo hhi
  have hb2 := call_body h hb1 hsv hsp2 hs2
  have hs2' := call_writes (o := 0) h hb1 hs2
  have ht2 : TurnWords m0 st2.data v q := ⟨
    keep_word h hs2' (by decide) (by decide) (by decide) ht1.idx,
    keep_word h hs2' (by decide) (by decide) (by decide) ht1.next,
    keep_word h hs2' (by decide) (by decide) (by decide) ht1.tablePtr,
    keep_word h hs2' (by decide) (by decide) (by decide) ht1.qlo,
    keep_word h hs2' (by decide) (by decide) (by decide) ht1.qhi⟩
  have hpc2 : st2.pc = Host.addrOf (k + b27Offset) := by simpa only [Nat.add_assoc, b26_next] using hp2
  have hB2 := (hsv.1 .rbx rfl).trans hB
  have h142 : reg st2.data .r14 = off (committedA m0) (16 * w.fromBit) := (hsv.1 .r14 rfl).trans h14
  let U := frameEnv m0 st2.data F [] (fun _ ↦ 0) 0
  have hU : U.WF := frame_only_wf h.stack hb2.fr.kept
  have hmU : Match U frameS st2.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hb2.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b27_in_code (by simp [b27]) hp) exit27 hU nofun hpc2 hmU fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hm27, hfw3, hws3, hlow, hhigh, hcnt, hend, hcell⟩ := ok27
  have hb3 := hb2.frameBlock h.stack hU hm3 hm27 (fun y hy ↦ ⟨(hfw3 y hy).1, (hfw3 y hy).2.trans (by decide)⟩)
  have hs3 := frame_stack_writes hU hm3 hws3 (by decide)
  have hs3' : SameOutside st2.data.dmem st3.data.dmem (Changed m0 [24]) := hs3.mono fun _ ↦ Or.inr
  have hpc3 : st3.pc = Host.addrOf (k + b28Offset) := by simpa only [PcOk, Nat.add_assoc, b27_next] using hp3
  have he : reg st3.data .rbx = off (committedA m0) (16 * (w.fromBit + w.len)) := by
    rw [show reg st3.data .rbx = _ from hm3.regs _ _ hend]
    change reg st2.data .r14 + (shift4 (.reg .rbx)).eval U = _
    have hs : (shift4 (.reg .rbx)).eval U = wnat (16 * w.len) := shl_nat U (x := .reg .rbx) hB2 4 (by decide)
    rw [h142, hs, off_add, Nat.mul_add]
  refine .done _ ⟨hpc3, ⟨hb3, frame_written hm3 (by decide) hlow hlo,
    (atoms_eq hm3 hcell (r := .r14) (List.mem_cons_self)).trans h142, (hm3.regs _ _ hhigh).trans hhi,
    by rw [first_to v hv]; exact hm3.regs _ _ hcnt, he⟩,
    ⟨keep_word h hs3' (by decide) (by decide) (by decide) ht2.idx,
     keep_word h hs3' (by decide) (by decide) (by decide) ht2.next,
     keep_word h hs3' (by decide) (by decide) (by decide) ht2.tablePtr,
     keep_word h hs3' (by decide) (by decide) (by decide) ht2.qlo,
     keep_word h hs3' (by decide) (by decide) (by decide) ht2.qhi⟩, ?_,
    kept_trans (hm1.kept hE) (kept_trans hsv.2 (hm3.kept hU))⟩
  exact ((hs1.mono fun _ hq ↦ hq.elim
      (fun ⟨i, hi, hq⟩ ↦ Or.inl ⟨i, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
        exact hi.elim Or.inl (fun hi ↦ Or.inr (Or.inr hi)), hq⟩) Or.inr).trans'
    (call_stack_writes h hb1 hs2)).trans'
    (hs3.mono fun _ hq ↦ hq.elim
      (fun ⟨i, hi, hq⟩ ↦ Or.inl ⟨i, by rw [List.mem_singleton] at hi; subst i; decide, hq⟩) Or.inr)

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
