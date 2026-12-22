module

public import NativeRustcVmX64.Tables.TableTerms.Read

/-! # The model's values and the lemmas the form and weight steps share -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeRustcVm (EWAt EWsAt ewsOf)

@[expose] public section

def dotF (m0 : MachineData) (fs : Array FormW) (xs : Array EW) : EW :=
  dot (fpw m0) (fs.map (·.evaluate xs))

def wt (m0 : MachineData) (i : Nat) : EW := (wts m0).getD i 0

end

public section

variable {m0 d d' : MachineData}

@[expose] def frameEW (m0 d : MachineData) (j : Nat) (x : EW) : Prop :=
  EWAt d.dmem (off (fb m0) j) x

theorem fw_ew {j : Nat} {x : EW} : FW m0 d (ewW j x) ↔ frameEW m0 d j x := by
  simp only [FW, ewW, frameEW, NativeRustcVm.Transcript.ewAt_iff, off_off,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

theorem saved_reg (h : Saved d d') (r : Reg64) (hr : calleeSaved r = true) :
    reg d' r = reg d r := h.1 r hr

theorem eval_xor [Kraken.Labels] {env : Env} (x y : Sym) :
    (Sym.bin .xor .W64 x y).eval env = x.eval env ^^^ y.eval env := rfl

theorem eval_ite [Kraken.Labels] {env : Env} (c : SBool) (x y : Sym) :
    (Sym.ite c x y).eval env = if c.eval env then x.eval env else y.eval env := rfl

theorem eval_ult [Kraken.Labels] {env : Env} (x y : Sym) :
    (SBool.cmp .ult .W64 x y).eval env = decide ((x.eval env).toNat < (y.eval env).toNat) := rfl

theorem eval_not [Kraken.Labels] (env : Env) (b : SBool) : (SBool.not b).eval env = !b.eval env := rfl

theorem toNat_bv {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
  by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ew_xor0 (x y : EW) : (x + y).c0.toBitVec = x.c0.toBitVec ^^^ y.c0.toBitVec := rfl

theorem ew_xor1 (x y : EW) : (x + y).c1.toBitVec = x.c1.toBitVec ^^^ y.c1.toBitVec := rfl

theorem ew_xor2 (x y : EW) : (x + y).c2.toBitVec = x.c2.toBitVec ^^^ y.c2.toBitVec := rfl

theorem slice_same {x n : BitVec 64} (h : Same m0.dmem d.dmem x (24 * n.toNat)) :
    slice d x n = slice m0 x n := by
  unfold slice
  rw [NativeRustcVm.ewsOf_congr (d := m0.dmem) fun j hj ↦ h j hj]

theorem slice_repr {p n : BitVec 64} {xs : Array EW} (hn : n.toNat = xs.size)
    (h : EWsAt d.dmem p xs.toList) : slice d p n = xs := by
  unfold slice
  rw [hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt h, Array.toArray_toList]

theorem itLocal [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
    {forms : Array (Array FormW)} (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6)
    {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState}
    (H : It a m0 i o xs s' d) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow m0 N) N)) :
    It a m0 i o xs s' d' := It.step h hi H hk hs fun _ hq ↦ .inl hq

end

end NativeRustcVmX64.Tables.TableTerms
