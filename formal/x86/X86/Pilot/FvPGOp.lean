module

public import X86.Pilot.FvPGOpStore3
public import X86.Pilot.FvPGH0

/-!
# `leanvm_fv_prove`'s guest: an instruction (49 to 49, 157 or the error)

`opStore`: `w119` from `A119` to 49 (`IOp (i + 1)`) or 157 (`IH0`). **`gOpOk`**: `opFill` (49 to 58), `opDisp` (58 to
92 or `Error::Guest`), `opGrow` (92 to 119), `opStore`. `GLeft3`: the guest's steps left, the hint records'.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

omit [XHost] [AllocModel] in
/-- `moreS`: the count against `i + 1`. -/
theorem moreS_eval [Labels] {env : Sym.Env} {n i : Nat} (hn : env.load 0 48 8 = BitVec.ofNat 64 n)
    (hr : env.regs .r13 = BitVec.ofNat 64 i) (hn' : n < 2 ^ 32) (hi : i + 1 < 2 ^ 32) :
    moreS.eval env = decide (n ≠ i + 1) := by
  show (!(CmpOp.apply .eq .W64 (env.load 0 48 8) (BinOp.apply .add .W64 (env.regs .r13) (BitVec.ofNat 64 1)))) = _
  rw [hn, hr]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, (cmpN (w := .W64) (by decide) hn' hi).1]
  by_cases h : n = i + 1 <;> simp [h]

/-- **An instruction pushed** (119 to 49 or 157). -/
theorem opStore (hp : Placed code k) (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)}
    {rest : List UInt8} {st : MachineState} (hA : A119 k K m i hd ops rest st) {R : MachineState → Prop}
    (c49 : ∀ st', At k K m 49 (IOp K m (i + 1)) st' → R st') (c157 : ∀ st', At k K m 157 (IH0 K m) st' → R st') :
    Eventually stepX R st := by
  have hB := hA.bd
  have hk := hB.kept
  have hls := hA.ls
  have hwf := E2_wf hpre hls hk hA.slt 0
  have hm := mS119 hB.rsp hA.rbp hA.r12 0
  obtain ⟨hli, hi⟩ := len_i hls
  have hn32 := hd_lt32 hls.run 1
  have hn : (E2 m st.data i 0).load 0 48 8 = BitVec.ofNat 64 (hd.getD 1 0) := by
    unfold E2
    rw [load_eq rfl (reg0 hpre hk).1 (by decide), show (48 : Nat) = 32 + 16 from rfl, fa_ptr]
    exact wAt hls.hd.1 (.head _)
  have hlt := hls.lt
  have hc := moreS_eval hn hA.r13 hn32 (by omega)
  refine walk_then hp w119 hwf (by walk_ret) hA.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · obtain ⟨hm1, hcd, hpc1⟩ := hh
    have h1 : moreS.eval (E2 m st.data i 0) = true := hcd.1
    rw [hc, decide_eq_true_eq] at h1
    have hsl := stLeaf hpre hA hm1
    exact .done _ (c49 st1 ⟨hpc1, hsl.bd, ⟨by rw [nOp_of hls.run]; omega,
      ⟨(hd, ops ++ [(opW rest).take (opLen (opW rest))]), rest.drop 48, hsl.run, hsl.rd, hsl.hd, hsl.ops⟩,
      hsl.rbp, hsl.r12, hsl.r13, hsl.own⟩⟩)
  · obtain ⟨hm1, hcd, hpc1⟩ := hh
    have h1 : moreS.eval (E2 m st.data i 0) = false := hcd.1
    rw [hc, decide_eq_false_iff_not, Classical.not_not] at h1
    have hsl := stLeaf hpre hA hm1
    exact .done _ (c157 st1 ⟨hpc1, hsl.bd, ⟨⟨(hd, ops ++ [(opW rest).take (opLen (opW rest))]), rest.drop 48,
      opsAll_of hsl.run h1.symm, hsl.rd, hsl.hd, hsl.ops⟩, hsl.own⟩⟩)

/-- **An instruction** (49 to 49, 157 or the error). -/
theorem gOpOk : GOpOk M k K Kn Kc := by
  intro hp hc m hpre i st hA
  refine opFill hp hc hpre hA fun hd ops rest st1 h58 => ?_
  refine opDisp hp hc hpre h58 (fun st2 h92 => ?_) (fun st' h => .inr (.inr h))
  refine opGrow hp hc hpre h92 fun st3 h119 => ?_
  exact opStore hp hpre h119 (fun st' h => .inl h) (fun st' h => .inr (.inl h))

/-- The guest's steps but 0's, 49's, 157's and 512's. -/
structure GLeft3 (M : Ms) (k K Kn Kc : Nat) : Prop where
  hint : GHintOk M k K Kn Kc

/-- The guest's steps but 0's and 512's, with 49's and 157's proved. -/
theorem gLeft3 (h : GLeft3 M k K Kn Kc) : GLeft2 M k K Kn Kc := ⟨gOpOk, h.hint⟩

end

end

end X86.Pilot.FvPG
