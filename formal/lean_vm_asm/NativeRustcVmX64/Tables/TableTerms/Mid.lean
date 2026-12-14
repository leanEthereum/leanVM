module

public import NativeRustcVmX64.Tables.TableTerms.Read

/-! # Common model and loop framing across the constraint and form calls -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeRustcVm (EWAt EWsAt ewsOf)

@[expose] public section

def dotC (m0 : MachineData) (i : Nat) (xs : Array EW) : EW :=
  dot ((cpw m0).extract (cursorAt i) (cursorAt i + (tb i).nConstraints))
    (constraintsW (tb i).opcode xs)

def dotF (m0 : MachineData) (fs : Array FormW) (xs : Array EW) : EW :=
  dot (fpw m0) (fs.map (·.evaluate xs))

def wt (m0 : MachineData) (i : Nat) : EW := (wts m0).getD i 0

def fR (m0 : MachineData) (i : Nat) : BitVec 64 := fA m0 + BitVec.ofNat 64 (23160 * i)

def saveTab [Labels] (m0 : MachineData) (i : Nat) : List (Nat × UInt64) :=
  [(104, .ofBitVec ((Labels.label tablesL).toBitVec + BitVec.ofNat 64 (16 + 40 * i))),
    (128, .ofBitVec (evi m0 i + 736#64))]

def saveCounts (i : Nat) : List (Nat × UInt64) :=
  [(112, .ofBitVec (BitVec.ofNat 64 (tb i).nConstraints)),
    (120, .ofBitVec (BitVec.ofNat 64 (cursorAt i)))]

def saveEval (m0 : MachineData) (i : Nat) : List (Nat × UInt64) := [(136, .ofBitVec (evi m0 i))]

def consW [Labels] (m0 : MachineData) (i : Nat) (f : EW) : List (Nat × UInt64) :=
  loopW m0 i f ++ saveTab m0 i ++ saveCounts i

structure Cm [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (acc : Acc)
    (xs : Array EW) (s' : TState) (d : MachineData) : Prop where
  bd : Bd m0 384 N slots (outs m0) 8 d
  fw : FW m0 d (consW m0 i acc.2.1)
  it : It a m0 i acc.2.2 xs s' d
  c : EWAt d.dmem (off (fb m0) 168) (dotC m0 i xs)
  rbx : reg d .rbx = evi m0 i
  r12 : reg d .r12 = BitVec.ofNat 64 (23160 * i)
  r13 : reg d .r13 = BitVec.ofNat 64 (tb i).width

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

theorem eval_add [Labels] {env : Env} (x y : Sym) :
    (Sym.bin .add .W64 x y).eval env = x.eval env + y.eval env := rfl

theorem eval_mul [Labels] {env : Env} (x y : Sym) :
    (Sym.bin .mul .W64 x y).eval env = x.eval env * y.eval env := rfl

theorem eval_xor [Labels] {env : Env} (x y : Sym) :
    (Sym.bin .xor .W64 x y).eval env = x.eval env ^^^ y.eval env := rfl

theorem eval_ite [Labels] {env : Env} (c : SBool) (x y : Sym) :
    (Sym.ite c x y).eval env = if c.eval env then x.eval env else y.eval env := rfl

theorem eval_ult [Labels] {env : Env} (x y : Sym) :
    (SBool.cmp .ult .W64 x y).eval env = decide ((x.eval env).toNat < (y.eval env).toNat) := rfl

theorem eval_not [Labels] (env : Env) (b : SBool) : (SBool.not b).eval env = !b.eval env := rfl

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

theorem itLocal [Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
    {forms : Array (Array FormW)} (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6)
    {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState}
    (H : It a m0 i o xs s' d) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow m0 N) N)) :
    It a m0 i o xs s' d' := It.step h hi H hk hs fun _ hq ↦ .inl hq

end

end NativeRustcVmX64.Tables.TableTerms
