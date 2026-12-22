module

public import NativeRustcVmX64.Ring.Weight.Basic

/-! `ring_weight` initializes the powers with a paired copy and, for odd lengths, one last copy. -/

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcVmX64.Transcript (after after_eq MidOk)
open NativeRustcVmX64.Arrays (eval_load eval_not eval_cmp_eq eval_reg)
open NativeRustcVmX64.Vm.RingWeight NativeVm.Model
open NativeRustcVm (EWAt)
open NativeRustcVm.Transcript (off off_off)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

private abbrev plusTwo : Sym := .bin .add .W64 (.lit 2) (.reg .rcx)
private abbrev pairFlag : SBool := (SBool.cmp .eq .W64 (.reg .rdx) plusTwo).not
private abbrev parityFlag : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .r13) (.lit 1)) (.lit 0)
private abbrev evenCount : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r13)) (.lit 62)

private def LiveRegs (S : SState) : Prop :=
  S.reg .r13 = some (.reg .r13) ∧ S.reg .r12 = some (.reg .r12) ∧
  S.reg .rbx = some (.reg .rbx) ∧ S.reg .rax = some (.reg .rax)

private instance (S : SState) : Decidable (LiveRegs S) := by unfold LiveRegs; infer_instance

private instance (S : SState) (r o : Nat) (a b c : Sym) : Decidable (Stores S r o a b c) := by
  unfold Stores
  infer_instance

private def PairCert (t : Nat) : Prop :=
  let S := after b8 (pairWin t)
  exec b8 (pairWin t) = some (S, .cond pairFlag label_20) ∧ MidOk 1104 8 slots S = true ∧
    Writes S (fun o n ↦ powerOff (2 * t) ≤ o ∧ o + n ≤ powerOff (2 * t + 2)) ∧
    Stores S 0 (powerOff (2 * t)) (.load 1 0 8) (.load 1 8 8) (.load 1 16 8) ∧
    Stores S 0 (powerOff (2 * t + 1)) (.load 1 24 8) (.load 1 32 8) (.load 1 40 8) ∧
    S.reg .rsi = some (.lit (24 + 48 * (t + 1))) ∧ S.reg .rcx = some plusTwo ∧
    S.reg .rdx = some (.reg .rdx) ∧ S.reg .r15 = some (.ptr 1 (-(48 * t : Nat) : Int)) ∧ LiveRegs S

private instance (t : Nat) : Decidable (PairCert t) := by
  unfold PairCert Writes
  infer_instance

private theorem pair_cert (t : Nat) (ht : t < 18) : PairCert t :=
  (show ∀ j : Fin 18, PairCert j.val from by decide +kernel) ⟨t, ht⟩

private def LastCert (i : Nat) : Prop :=
  let S := after b10 (lastWin i)
  exec b10 (lastWin i) = some (S, .fall) ∧ MidOk 1104 8 slots S = true ∧
    Writes S (fun o n ↦ powerOff i ≤ o ∧ o + n ≤ powerOff (i + 1)) ∧
    Stores S 0 (powerOff i) (.load 1 0 8) (.load 1 8 8) (.load 1 16 8) ∧
    S.reg .r15 = some (.ptr 1 (-(24 * i : Nat) : Int)) ∧ LiveRegs S

private instance (i : Nat) : Decidable (LastCert i) := by
  unfold LastCert LiveRegs Writes Stores
  infer_instance

private theorem last_cert (i : Nat) (hi : i < 36) : LastCert i :=
  (show ∀ j : Fin 36, LastCert j.val from by decide +kernel) ⟨i, hi⟩

private theorem initCert : MidOk 1104 8 slots (after b7 stk) = true ∧ (after b7 stk).mem = [] ∧
    (after b7 stk).reg .rsi = some (.lit 24) ∧ (after b7 stk).reg .rcx = some (.lit 0) ∧
    (after b7 stk).reg .rdx = some evenCount ∧ (after b7 stk).reg .r15 = some (.reg .r15) ∧
    LiveRegs (after b7 stk) := by unfold LiveRegs; decide +kernel

private theorem testCert : MidOk 1104 8 slots (after b9 stk) = true ∧ (after b9 stk).mem = [] ∧
    (after b9 stk).reg .rcx = some (.reg .rcx) ∧ (after b9 stk).reg .r15 = some (.reg .r15) ∧
    LiveRegs (after b9 stk) := by unfold LiveRegs; decide +kernel

private theorem countMask {x : BitVec 64} (h : x.toNat ≤ 36) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) 62#64 = BitVec.ofNat 64 (2 * (x.toNat / 2)) := by
  have hw : x.toNat &&& 62 = 2 * (x.toNat / 2) :=
    (show ∀ j : Fin 37, j.val &&& 62 = 2 * (j.val / 2) from by decide) ⟨x.toNat, by omega⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, toNat_low, toNat_ext, BitVec.toNat_and, BitVec.toNat_ofNat]
  simp only [Width.bits, Nat.mod_mod, show (62 : Nat) % 2 ^ 64 % 2 ^ 32 = 62 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32), hw, Nat.mod_eq_of_lt (by omega)]

private theorem evenTest (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x 1#64) 0#64 = decide (x.toNat % 2 = 0) := by
  apply Bool.eq_iff_iff.2
  simp only [CmpOp.apply, beq_iff_eq, BitVec.toNat_eq, BinOp.apply, toNat_low, toNat_ext,
    BitVec.toNat_and, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [show Width.W8.bits = 8 from rfl, show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
  omega

private abbrev Copied (m : MachineData) (c : Nat) (d : MachineData) :=
  ∀ i < c, EWAt d.dmem (power m i) (R m i)

private structure PairInv (m : MachineData) (t : Nat) (d : MachineData) : Prop where
  frame : Ctx m 8 d
  live : CopyLive m d
  powers : Copied m (2 * t) d
  rsi : reg d .rsi = BitVec.ofNat 64 (24 + 48 * t)
  rcx : reg d .rcx = BitVec.ofNat 64 (2 * t)
  rdx : reg d .rdx = BitVec.ofNat 64 (2 * (nR m / 2))

private theorem inputPtr [Kraken.Labels] {m d : MachineData} {n o : Nat} :
    (Sym.ptr 1 (-(o : Int))).eval (E m d [(off (rPtr m) o, n)] 0) = rPtr m := by
  change (rPtr m + BitVec.ofNat 64 o) + BitVec.ofInt 64 (-(o : Int)) = _
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc]
  simp

public section

variable [Host] {m d d' : MachineData} {k : Nat}

abbrev CopyDone (m : MachineData) (k : Nat) (s : MachineState) :=
  s.pc = Host.addrOf (k + b11Offset) ∧ Ctx m 8 s.data ∧ CopyLive m s.data ∧ PowAt m s.data (P m 0)

private theorem liveKeep (h : RingWeightPre m) {rs : List (BitVec 64 × Nat)} {S : SState}
    (hwf : (E m d rs 0).WF) (hm : Match (E m d rs 0) S d') (hl : LiveRegs S)
    (h15 : reg d' .r15 = rPtr m) (live : CopyLive m d)
    (hw : Writes S (fun o _ ↦ 152 ≤ o)) : CopyLive m d' := by
  obtain ⟨h13, h12, hb, ha⟩ := hl
  refine ⟨(hm.regs .r13 _ h13).trans live.r13, h15, (hm.regs .r12 _ h12).trans live.r12,
    (hm.regs .rbx _ hb).trans live.rbx, (hm.regs .rax _ ha).trans live.rax, ?_, ?_⟩
  · exact keepWord live.out (fun i h0 h1 ↦ blockKeep h hwf hm (by omega) fun w hw' ↦
      ⟨(hw w hw').1, .inl (by have := (hw w hw').2; omega)⟩)
  · exact keepWord live.qPtr (fun i h0 h1 ↦ blockKeep h hwf hm (by omega) fun w hw' ↦
      ⟨(hw w hw').1, .inl (by have := (hw w hw').2; omega)⟩)

private theorem prefixKeep (h : RingWeightPre m) {rs : List (BitVec 64 × Nat)} {S : SState} {c : Nat}
    (hwf : (E m d rs 0).WF) (hm : Match (E m d rs 0) S d') (hc : c ≤ nR m)
    (hw : Writes S (fun o _ ↦ powerOff c ≤ o)) (hp : Copied m c d) : Copied m c d' := by
  have hn : nR m ≤ 36 := h.2.1
  intro i hi
  exact keepEW (hp i hi) fun j hj1 hj2 ↦ blockKeep h hwf hm
    (by change j < 192 + 24 * i + 24 at hj2; omega) fun w hw' ↦
      ⟨(hw w hw').1, .inl (by
        have hLo : 192 + 24 * c ≤ w.off := (hw w hw').2
        change j < 192 + 24 * i + 24 at hj2
        omega)⟩

private theorem copyStored (h : RingWeightPre m) (hc : Ctx m 8 d) {S : SState} {i o n : Nat}
    (hm : Match (E m d [(off (rPtr m) o, n)] 0) S d') (hi : i < nR m) {p : Nat} (ha : o + p = 24 * i)
    (hs : Stores S 0 (powerOff i) (.load 1 p 8) (.load 1 (p + 8) 8) (.load 1 (p + 16) 8)) :
    EWAt d'.dmem (power m i) (R m i) := by
  have hn : nR m ≤ 36 := h.2.1
  have hw := stored hm (by change 192 + 24 * i + 24 ≤ 1112; omega) hs
  have hR := inputEW h hc h.2.2.1.1 h.2.2.1.2 hi
  have hR' : EWAt d.dmem (off ((E m d [(off (rPtr m) o, n)] 0).base 1) p) (R m i) := by
    change EWAt d.dmem (off (off (rPtr m) o) p) (R m i)
    rwa [off_off, ha]
  obtain ⟨a, b, c⟩ := ewLoad hR'
  rw [eval_load, eval_load, eval_load, a, b, c] at hw
  exact hw

private theorem pairTurn (hp : Placed code k) (h : RingWeightPre m) {t : Nat} {s : MachineState}
    (ht : t < nR m / 2) (hpc : s.pc = Host.addrOf (k + b8Offset)) (I : PairInv m t s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      s'.pc = Host.addrOf (k + (if t + 1 = nR m / 2 then b9Offset else b8Offset)) ∧ PairInv m (t + 1) s'.data) s := by
  have hn : nR m ≤ 36 := h.2.1
  have hwf := wfWin (ret := 0) h I.frame (a := rPtr m) (n := 24 * nR m) h.2.2.1.1 h.2.2.1.2
    (o := 48 * t) (k := 48) (by omega) (by decide)
  have hm : Match (E m s.data [(off (rPtr m) (48 * t), 48)] 0) (pairWin t) s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨I.frame.frame.rsp_eval, I.rsi, ?_, trivial⟩ trivial trivial trivial
    exact I.live.r15.trans inputPtr.symm
  obtain ⟨hExec, hMid, hw, hst0, hst1, hsi, hcx, hdx, h15, hLive⟩ := pair_cert t (by omega)
  refine exec_at (placed hp b8_in_code) hExec hwf (by intro l hh; cases hh) hpc hm fun s' hm' hpc' ↦ .done _ ?_
  have h0 := copyStored h I.frame hm' (i := 2 * t) (by omega) (p := 0) (by omega) hst0
  have h1 := copyStored h I.frame hm' (i := 2 * t + 1) (by omega) (p := 24) (by omega) hst1
  have old := prefixKeep h hwf hm' (by omega : 2 * t ≤ nR m)
    (fun w hW ↦ ⟨(hw w hW).1, (hw w hW).2.1⟩) I.powers
  have hc : Ctx m 8 s'.data := blockLow h I.frame hwf hm' hMid fun w hW ↦
    ⟨(hw w hW).1, by have hHi : w.off + w.n ≤ 192 + 24 * (2 * t + 2) := (hw w hW).2.2; omega⟩
  have r15 : reg s'.data .r15 = rPtr m := (hm'.regs .r15 _ h15).trans inputPtr
  have nextCX : plusTwo.eval (E m s.data [(off (rPtr m) (48 * t), 48)] 0) = BitVec.ofNat 64 (2 * (t + 1)) := by
    change 2#64 + reg s.data .rcx = _
    rw [I.rcx, ← BitVec.ofNat_add]
    congr 1
    omega
  refine ⟨?_, hc, liveKeep h hwf hm' hLive r15 I.live
    (fun w hW ↦ ⟨(hw w hW).1, by have hLo : 192 + 24 * (2 * t) ≤ w.off := (hw w hW).2.1; omega⟩), ?_,
    hm'.regs .rsi _ hsi, (hm'.regs .rcx _ hcx).trans nextCX, (hm'.regs .rdx _ hdx).trans I.rdx⟩
  · have hflag : pairFlag.eval (E m s.data [(off (rPtr m) (48 * t), 48)] 0) =
        !(BitVec.ofNat 64 (2 * (nR m / 2)) == BitVec.ofNat 64 (2 * (t + 1))) := by
      unfold pairFlag
      rw [eval_not, eval_cmp_eq, eval_reg, Env.ofMachine_regs]
      change Bool.not (reg s.data .rdx == plusTwo.eval (E m s.data [(off (rPtr m) (48 * t), 48)] 0)) = _
      rw [I.rdx, nextCX]
    simp only [PcOk, hflag, Nat.add_assoc, b8_next] at hpc'
    rw [ofNat_beq (by omega) (by omega)] at hpc'
    by_cases hz : t + 1 = nR m / 2
    · have he : 2 * (nR m / 2) = 2 * (t + 1) := by omega
      simpa [hz, he] using hpc'
    · have he : 2 * (nR m / 2) ≠ 2 * (t + 1) := by omega
      have hb : Kraken.Labels.label! label_20 = Host.addrOf (k + b8Offset) := hp.label label_20_at
      simpa [hz, he, hb] using hpc'
  · intro j hj
    by_cases hlt : j < 2 * t
    · exact old j hlt
    · obtain rfl | rfl : j = 2 * t ∨ j = 2 * t + 1 := by omega
      · exact h0
      · exact h1

private theorem lastCell (hp : Placed code k) (h : RingWeightPre m) {s : MachineState} {i : Nat}
    (hi : i + 1 = nR m) (hpc : s.pc = Host.addrOf (k + b10Offset)) (hc : Ctx m 8 s.data)
    (hcx : reg s.data .rcx = BitVec.ofNat 64 i) (live : CopyLive m s.data) (old : Copied m i s.data) :
    Eventually (step1 Host.exe) (CopyDone m k) s := by
  have hn : nR m ≤ 36 := h.2.1
  have hwf := wfWin (ret := 0) h hc (a := rPtr m) (n := 24 * nR m) h.2.2.1.1 h.2.2.1.2
    (o := 24 * i) (k := 24) (by omega) (by decide)
  have hm : Match (E m s.data [(off (rPtr m) (24 * i), 24)] 0) (lastWin i) s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, hcx, ?_, trivial⟩ trivial trivial trivial
    exact live.r15.trans inputPtr.symm
  obtain ⟨hExec, hMid, hw, hst, h15, hLive⟩ := last_cert i (by omega)
  refine exec_at (placed hp b10_in_code) hExec hwf (by intro l hh; cases hh) hpc hm fun s' hm' hpc' ↦ .done _ ?_
  have new := copyStored h hc hm' (i := i) (by omega) (p := 0) (by omega) hst
  have old' := prefixKeep h hwf hm' (by omega : i ≤ nR m) (fun w hW ↦ ⟨(hw w hW).1, (hw w hW).2.1⟩) old
  have r15 : reg s'.data .r15 = rPtr m := (hm'.regs .r15 _ h15).trans inputPtr
  refine ⟨by simpa only [PcOk, Nat.add_assoc, b10_next] using hpc',
    blockLow h hc hwf hm' hMid (fun w hW ↦ ⟨(hw w hW).1, by
      have hHi : w.off + w.n ≤ 192 + 24 * (i + 1) := (hw w hW).2.2
      omega⟩),
    liveKeep h hwf hm' hLive r15 live (fun w hW ↦ ⟨(hw w hW).1, by
      have hLo : 192 + 24 * i ≤ w.off := (hw w hW).2.1
      omega⟩), ⟨?_⟩⟩
  intro j hj
  rw [pZero m hj]
  by_cases hlt : j < i
  · exact old' j hlt
  · obtain rfl : j = i := by omega
    exact new

private theorem copyEnd (hp : Placed code k) (h : RingWeightPre m) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b9Offset)) (I : PairInv m (nR m / 2) s.data) :
    Eventually (step1 Host.exe) (CopyDone m k) s := by
  have hExec : exec b9 stk = some (after b9 stk, .cond parityFlag label_5) :=
    run_b9.trans (by rw [after_eq run_b9])
  have hwf := wfBare (ret := 0) h I.frame
  obtain ⟨hMid, hm0, hcx, h15, hLive⟩ := testCert
  refine exec_at (placed hp b9_in_code) hExec hwf (by intro l hh; cases hh) hpc (stkMatch I.frame)
    fun s' hm' hpc' ↦ ?_
  have noWrites {p : Nat → Nat → Prop} : Writes (after b9 stk) p := fun w hW ↦ by rw [hm0] at hW; cases hW
  have hc := blockLow h I.frame hwf hm' hMid noWrites
  have live := liveKeep h hwf hm' hLive ((hm'.regs .r15 _ h15).trans I.live.r15) I.live noWrites
  have old := prefixKeep h hwf hm' (by omega : 2 * (nR m / 2) ≤ nR m) noWrites I.powers
  have ev : parityFlag.eval (E m s.data [] 0) = decide (nR m % 2 = 0) := by
    change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg s.data .r13) 1#64) 0#64 = _
    rw [I.live.r13, evenTest]
  simp only [PcOk, ev, Nat.add_assoc, b9_next] at hpc'
  by_cases hev : nR m % 2 = 0
  · have hb : Kraken.Labels.label! label_5 = Host.addrOf (k + b11Offset) := hp.label label_5_at
    refine .done _ ⟨by simpa [hev, hb] using hpc', hc, live, ⟨fun i hi ↦ ?_⟩⟩
    rw [pZero m hi]
    exact old i (by omega)
  · exact lastCell hp h (i := 2 * (nR m / 2)) (by omega) (by simpa [hev] using hpc') hc
      ((hm'.regs .rcx _ hcx).trans I.rcx) live old

private theorem copyLoop (hp : Placed code k) (h : RingWeightPre m) {s : MachineState} {t : Nat}
    (hpc : s.pc = Host.addrOf (k + b8Offset)) (ht : t < nR m / 2) (I : PairInv m t s.data) :
    Eventually (step1 Host.exe) (CopyDone m k) s := by
  let Inv : Nat → MachineState → Prop := fun n s ↦ ∃ t, t < nR m / 2 ∧ n = nR m / 2 - t ∧
    s.pc = Host.addrOf (k + b8Offset) ∧ PairInv m t s.data
  refine Sym.loop Inv ?_ ⟨t, ht, rfl, hpc, I⟩
  intro n st hs
  obtain ⟨t, ht, hn, hpc, hI⟩ := hs
  refine Eventually.bind (pairTurn hp h ht hpc hI) fun st' ⟨hpc', hi⟩ ↦ ?_
  by_cases he : t + 1 = nR m / 2
  · rw [ite_eq_left he] at hpc'
    rw [he] at hi
    exact (copyEnd hp h hpc' hi).mono fun _ hh ↦ .inl hh
  · rw [ite_eq_right he] at hpc'
    exact .done _ (.inr ⟨nR m / 2 - (t + 1), by omega, t + 1, by omega, rfl, hpc', hi⟩)

/-- The nontrivial initial copy: paired elements followed by the last odd element, if any. -/
theorem copyPairs (hp : Placed code k) (h : RingWeightPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hc : Ctx m 8 st.data) (hr : 2 ≤ nR m)
    (live : CopyLive m st.data) : Eventually (step1 Host.exe) (CopyDone m k) st := by
  have hExec : exec b7 stk = some (after b7 stk, .fall) := run_b7.trans (by rw [after_eq run_b7])
  obtain ⟨hMid, hw, hsi, hcx, hdx, h15, hLive⟩ := initCert
  have hwf := wfBare (ret := 0) h hc
  refine exec_at (placed hp b7_in_code) hExec hwf (by intro l hh; cases hh) hpc (stkMatch hc)
    fun s' hm' hpc' ↦ ?_
  have noWrites {p : Nat → Nat → Prop} : Writes (after b7 stk) p := fun w hW ↦ by rw [hw] at hW; cases hW
  have hv : reg s'.data .rdx = BitVec.ofNat 64 (2 * (nR m / 2)) := by
    change s'.data.regs.get64 .rdx = _
    rw [hm'.regs .rdx _ hdx]
    change BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st.data .r13)) 62#64 = _
    rw [live.r13, countMask h.2.1]
  exact copyLoop hp h (t := 0) (by simpa only [PcOk, Nat.add_assoc, b7_next] using hpc') (by omega)
    ⟨blockLow h hc hwf hm' hMid noWrites,
      liveKeep h hwf hm' hLive ((hm'.regs .r15 _ h15).trans live.r15) live noWrites,
      fun i hi ↦ False.elim (Nat.not_lt_zero i hi), hm'.regs .rsi _ hsi, hm'.regs .rcx _ hcx, hv⟩

/-- The one-element input skips the paired loop. -/
theorem copyLast (hp : Placed code k) (h : RingWeightPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (hc : Ctx m 8 st.data) (hr : nR m = 1)
    (hcx : reg st.data .rcx = 0#64) (live : CopyLive m st.data) :
    Eventually (step1 Host.exe) (CopyDone m k) st :=
  lastCell hp h (i := 0) hr.symm hpc hc hcx live (fun i hi ↦ False.elim (Nat.not_lt_zero i hi))

end
end NativeRustcVmX64.Ring.Weight
