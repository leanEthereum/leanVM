module

public import X86.Pilot.NC26LayK
public import X86.Pilot.NC26Walks

/-!
# `New_call_26`: the contract

The pool task of `AdditiveNttF64::top_layers` (`crates/stable_prover/pcs/src/ntt.rs`, through `parallel::chunks_mut`
and `for_each`): for each task `t` of the range `[s, e)` in RSI and RDX, `layers` on the `width = 2^g` runs from run
`width t` (16 bytes each, a pointer and a length) at layer `layer`, index `t / n_runs`. The closure in RDI: `&self`'s
value at 0, `&layer` at 8, `&n_runs` at 16, the runs' pointer at 24, `width` at 32, the runs' count at 40. A task's
runs are `min(width, count - width t)`; the precondition keeps every task of the range whole (`full`), so `layers`
gets `2^g` of them. `n_runs = 0` traps (`ud2`): the precondition excludes it.

The precondition: the stack (`K`: the task's frame, `layers`' and `__rust_alloc`'s below it) data memory, not
wrapping, apart from the registry; DF clear; every range the task reads (`Ap`: the closure, `layer`, `n_runs`, the
runs' array, `self`, `butterfly`'s table) data memory, not wrapping, apart from the stack, the registry and every
run of the range; each task's runs equal in length (below `2^60`), data memory, apart from the stack, the registry and
each other; the twiddle rows of layers `layer..layer + g` as `layers` asks, apart from every run of the range.

The postcondition: run `j` of task `t` is `layers`' output on the task's runs from the entry's (`outW`); every byte
outside the range's runs, the stack below the return address, the registry and bytes not data memory at the entry as
it was; the registry's entries at the entry's data memory kept (`RegKept`); the callee-saved registers kept.
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

/-- The arguments: the closure, the range. -/
def envOf (m : MachineData) : BitVec 64 := reg m .rdi
def sOf (m : MachineData) : Nat := (reg m .rsi).toNat
def eOf (m : MachineData) : Nat := (reg m .rdx).toNat
abbrev ea (m : MachineData) (o : Nat) : BitVec 64 := envOf m + BitVec.ofNat 64 o
/-- The captures: `self`, `&layer`, `&n_runs`, the runs' pointer, `width`, the runs' count. -/
def selfP (m : MachineData) : BitVec 64 := word m.dmem (envOf m)
def layP (m : MachineData) : BitVec 64 := word m.dmem (ea m 8)
def nrP (m : MachineData) : BitVec 64 := word m.dmem (ea m 16)
def rsB (m : MachineData) : BitVec 64 := word m.dmem (ea m 24)
def cs (m : MachineData) : Nat := (word m.dmem (ea m 32)).toNat
def tot (m : MachineData) : Nat := (word m.dmem (ea m 40)).toNat
def layN (m : MachineData) : Nat := (word m.dmem (layP m)).toNat
def nr (m : MachineData) : Nat := (word m.dmem (nrP m)).toNat
def g (m : MachineData) : Nat := Nat.log2 (cs m)
/-- Run `k`'s pointer and length (in words). -/
def rp (m : MachineData) (k : Nat) : BitVec 64 := word m.dmem (rsB m + BitVec.ofNat 64 (16 * k))
def rl (m : MachineData) (k : Nat) : Nat := (word m.dmem (rsB m + BitVec.ofNat 64 (16 * k + 8))).toNat
/-- The twiddles, task `t`'s index and pairs. -/
def tw (m : MachineData) : Nat → BitVec 64 → BitVec 64 := TransformCache.twv m.dmem (selfP m)
def idx (m : MachineData) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (t / nr m)
def P (m : MachineData) (t : Nat) : List Lay.Pair := Lay.preP (tw m) (g m) (layN m) (idx m t) (g m)
/-- Run `k`'s word `w` at the entry; run `j` of task `t`'s word `w` at the end. -/
def v0 (m : MachineData) (k w : Nat) : BitVec 64 := word m.dmem (rp m k + BitVec.ofNat 64 (8 * w))
def outW (m : MachineData) (t j w : Nat) : BitVec 64 := Lay.colF (P m t) (fun k => v0 m (cs m * t + k) w) j

/-- The frame: from `layers`' return address up. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 80

/-- The caller's words: the pushes and the return address, from `B`. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r13), (56, reg m .r14), (64, reg m .r15), (72, reg m .rbp),
    (80, word m.dmem (rspOf m))]

/-- A byte of runs `[lo, hi)`. -/
def InR (m : MachineData) (lo hi : Nat) (q : BitVec 64) : Prop :=
  ∃ k, lo ≤ k ∧ k < hi ∧ InRange (rp m k) (8 * rl m k) q

section
variable [AllocModel] [XHostV]

/-- The stack: the task's frame, `layers`' and `__rust_alloc`'s, below the return address. -/
def K (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 272)

/-- A range the task reads: data memory, not wrapping, apart from the stack, the registry and the range's runs. -/
structure Ap (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  ks : Apart a n (K m) (stack + 280)
  g : Apart a n base size
  r : ∀ k, cs m * sOf m ≤ k → k < cs m * eOf m → Apart a n (rp m k) (8 * rl m k)

/-- Run `k`: data memory, not wrapping, apart from the stack and the registry. -/
structure RunOk (m : MachineData) (k : Nat) : Prop where
  map : Mapped m.dmem (rp m k) (8 * rl m k)
  nw : NoWrap (rp m k) (8 * rl m k)
  ks : Apart (rp m k) (8 * rl m k) (K m) (stack + 280)
  g : Apart (rp m k) (8 * rl m k) base size

/-- The precondition. -/
structure Pre (m : MachineData) : Prop where
  kLo : stack + 272 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (K m) (stack + 280)
  kNw : NoWrap (K m) (stack + 280)
  kG : Apart (K m) (stack + 280) base size
  df : m.df = false
  env : Ap m (envOf m) 48
  lay : Ap m (layP m) 8
  nrA : Ap m (nrP m) 8
  ln : Apart (layP m) 8 (nrP m) 8
  nr0 : 0 < nr m
  pw : cs m = 2 ^ g m
  g32 : g m < 32
  full : cs m * eOf m ≤ tot m
  rs : Ap m (rsB m) (16 * tot m)
  lenEq : ∀ t, sOf m ≤ t → t < eOf m → ∀ j < cs m, rl m (cs m * t + j) = rl m (cs m * t)
  Llt : ∀ t, sOf m ≤ t → t < eOf m → rl m (cs m * t) < 2 ^ 60
  runs : ∀ k, cs m * sOf m ≤ k → k < cs m * eOf m → RunOk m k
  disj : ∀ k k', cs m * sOf m ≤ k → k < cs m * eOf m → cs m * sOf m ≤ k' → k' < cs m * eOf m →
    k ≠ k' →
    Apart (rp m k) (8 * rl m k) (rp m k') (8 * rl m k')
  self : Ap m (selfP m) 32
  rows : ∀ i < g m, Lay.Row m.dmem (selfP m) (layN m + i) (K m) (stack + 280) base size
  rowsR : ∀ i < g m, ∀ k, cs m * sOf m ≤ k → k < cs m * eOf m →
    Apart (TransformCache.rowAt m.dmem (selfP m) (layN m + i)) (8 * (layN m + i)) (rp m k) (8 * rl m k)
  tb : Ap m Lay.tbl 16
  g0 : word m.dmem Lay.tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (Lay.tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1

/-- What tasks `[s, t)` may write: their runs, the stack below the return address, the registry, bytes not data
memory at the entry. -/
def Wr (m : MachineData) (t : Nat) (q : BitVec 64) : Prop :=
  InR m (cs m * sOf m) (cs m * t) q ∨ InRange (K m) (stack + 272) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- Tasks `[s, t)` done: their runs `layers`' output. -/
def Done (m : MachineData) (d : DataMem) (t : Nat) : Prop :=
  ∀ t', sOf m ≤ t' → t' < t → ∀ j < cs m, ∀ w < rl m (cs m * t'),
    word d (rp m (cs m * t' + j) + BitVec.ofNat 64 (8 * w)) = outW m t' j w

/-- The postcondition. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ RegKept m m' ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The loop's head with tasks `[s, t)` done. -/
structure Hd (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  lo : sOf m ≤ t
  lt : t < eOf m
  rax : reg st.data .rax = BitVec.ofNat 64 t
  rbx : reg st.data .rbx = BitVec.ofNat 64 (cs m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (tot m - cs m * t)
  rbp : reg st.data .rbp = layP m
  r13 : reg st.data .r13 = BitVec.ofNat 64 (16 * cs m)
  r15 : reg st.data .r15 = rsB m + BitVec.ofNat 64 (16 * (cs m * t))
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  w8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = selfP m
  w16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = nrP m
  w24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = reg m .rdx
  cf : CallFrame m (B m) (ws m) st.data
  done : Done m st.data.dmem t
  fr : SameOutside m.dmem st.data.dmem (Wr m t)
  rk : RegKept m st.data

/-- Back from task `t`'s `layers` at directive 44. -/
structure AtB (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  lo : sOf m ≤ t
  lt : t < eOf m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (cs m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tot m - cs m * (t + 1))
  rbp : reg st.data .rbp = layP m
  r13 : reg st.data .r13 = BitVec.ofNat 64 (16 * cs m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (t + 1)
  r15 : reg st.data .r15 = rsB m + BitVec.ofNat 64 (16 * (cs m * t))
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  w8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = selfP m
  w16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = nrP m
  w24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = reg m .rdx
  cf : CallFrame m (B m) (ws m) st.data
  done : Done m st.data.dmem (t + 1)
  fr : SameOutside m.dmem st.data.dmem (Wr m (t + 1))
  rk : RegKept m st.data

end

end

end X86.Pilot.NC26
