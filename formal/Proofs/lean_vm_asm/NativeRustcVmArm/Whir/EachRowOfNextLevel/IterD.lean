module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.IterC

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Vm.EachRowOfNextLevel NativeVm.Model
open NativeRustcVm (Region EWAt)

public section

variable {k j : Nat} {m0 d : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW}

/-- The compiler counts bytes of unvisited queries. Even at the address space's endpoint the
comparison against eight detects the final query, not a wrapped counter's zero. -/
theorem lastQuery (h : Ctx a q rows m0) (hj : j < nr m0) :
    BitVec.ofNat 64 (8 * (nr m0 - j)) = 8#64 ↔ j + 1 = nr m0 := by
  have hn := queryLen h
  constructor
  · intro he
    have ht := congrArg BitVec.toNat he
    change (8 * (nr m0 - j)) % 2 ^ 64 = 8 at ht
    omega
  · intro he
    rw [← he, Nat.add_sub_cancel_left]

variable [Host]

/-- The second product is copied to the mutable power. The loop then either enters the next
query with its updated accumulator, or returns success, with the last power stored too. -/
theorem finishRow (hp : Placed code k) (h : Ctx a q rows m0) (hj : j < nr m0)
    {b w w' : EW} (hI : Ready m0 d j b w) (hprod : EWAt d.dmem (prodAddr m0) w')
    (hmodel : remaining rows m0 (j + 1) (b, w') = remaining rows m0 0 (0, 1))
    {R : MachineState → Prop}
    (finish : ∀ st, FR m0 st → EWAt st.dmem (bat m0) b →
      remaining rows m0 0 (0, 1) = some (b, w') → Eventually (step1 Host.exe) R (atBlock k b10Offset st))
    (loop : ∀ st, Inv rows m0 (j + 1) st b w' → Eventually (step1 Host.exe) R (atBlock k b3Offset st)) :
    Eventually (step1 Host.exe) R (atBlock k b9Offset d) := by
  let e := envAt m0 d [(pow m0, 24)]
  have w0 : e.WF := wfInput h.stk hI.frame h.win
  have m0' : Match e powerS d := oneMatch h.stk hI.frame hI.cur.ptrs.x25
  obtain ⟨load0, load1, load2⟩ := EachRow.loadEW (env := e) (r := 0) (o := 2120) hprod
  refine exec_then (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b9 w0 m0' fun st1 hm1 pc1 ↦ ?_
  obtain ⟨f1, mem1⟩ := blockOutput h.stk hI.frame h.win (.tail _ (.head _)) w0 m0' hm1 rfl (by decide +kernel)
  have b1 := keepEW hI.acc.batAt h.bin.1.2 h.win.1.2 h.bw mem1
  have w1 : EWAt st1.data.dmem (pow m0) w' := by
    have hwr := EachRow.writeEW hm1 (r := 1) (o := 0) (sz := 24) (b := pow m0) rfl (by decide)
      (.load 0 2120 8) (.load 0 2128 8) (.load 0 2136 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change EWAt st1.data.dmem (off (pow m0) 0) ⟨UInt64.ofBitVec (e.load 0 2120 8),
      UInt64.ofBitVec (e.load 0 2128 8), UInt64.ofBitVec (e.load 0 2136 8)⟩ at hwr
    rw [off_zero, load0, load1, load2] at hwr
    exact hwr
  have pc1' : st1.pc = if rg d .X27 = 8#64 then Host.addrOf (k + b10Offset) else Kraken.Labels.label! label_2 := by
    simpa [PcOk, SBool.eval, Sym.eval, CmpOp.apply, Sym.low_W64, Nat.add_assoc, b9_next,
      show e.regs .X27 = rg d .X27 from rfl] using pc1
  have hcount := lastQuery h hj
  by_cases hend : j + 1 = nr m0
  · have hex : rg d .X27 = 8#64 := hI.cur.x27.trans (hcount.mpr hend)
    have he : st1.pc = Host.addrOf (k + b10Offset) := by simp only [pc1', hex, ↓reduceIte]
    rw [← atBlock_eq he]
    rw [remaining_end (j + 1) (by rw [qs_size, hend])] at hmodel
    exact finish _ f1 b1 hmodel.symm
  · have hex : rg d .X27 ≠ 8#64 := fun he ↦ hend (hcount.mp (hI.cur.x27.symm.trans he))
    have he : st1.pc = Host.addrOf (k + b3Offset) := by
      simpa only [pc1', hex, ↓reduceIte] using hp.label (j := b3Offset) label_2_at
    rw [← atBlock_eq he]
    have c := hI.cur
    have p : Ptrs m0 st1.data :=
      ⟨(hm1.regs .X21 (.reg .X21) rfl).trans c.ptrs.x21, (hm1.regs .X24 (.reg .X24) rfl).trans c.ptrs.x24,
        (hm1.regs .X25 (.ptr 1 0) rfl).trans (show off (pow m0) 0 = pow m0 from off_zero _),
        (hm1.regs .X28 (.reg .X28) rfl).trans c.ptrs.x28,
        (hm1.regs .X29 (.reg .X29) rfl).trans c.ptrs.x29⟩
    have x22 : rg st1.data .X22 = queryAddr m0 (j + 1) := (hm1.regs .X22 (.reg .X22) rfl).trans c.x22
    have x27 : rg st1.data .X27 = BitVec.ofNat 64 (8 * (nr m0 - (j + 1))) := by
      refine (hm1.regs .X27 (.bin .sub .W64 (.reg .X27) (.lit 8)) rfl).trans ?_
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
      change rg d .X27 - 8#64 = _
      rw [c.x27]
      have hn : 8 * (nr m0 - j) = 8 * (nr m0 - (j + 1)) + 8 := by omega
      rw [hn, BitVec.ofNat_add]
      bv_omega
    exact loop _ ⟨f1, p, x22, x27, by omega, ⟨b1, w1⟩, hmodel⟩

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
