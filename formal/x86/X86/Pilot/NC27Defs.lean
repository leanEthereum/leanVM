module

public import X86.Pilot.TfBDefs
public import X86.Pilot.DispatchAlloc
public import X86.Pilot.NC27Walks

/-!
# `New_call_27`: the contract

The pool task of `AdditiveNttF64::transform` (`crates/stable_prover/pcs/src/ntt.rs`, through `parallel::chunks_mut`
and `for_each`): for each task `t` of the range `[s, e)` in RSI and RDX, `transform_block` on the first `(block, out)`
element of chunk `t` (32 bytes each: the block's pointer and length in words, `out`'s pointer and length in digests),
at layer `split`, index `t`, with `done` (its data and vtable). The closure in RDI: `self` at 0, `&num_ntts` at 8,
`&split` at 16, `done`'s data at 24 and vtable at 32, the elements' pointer at 40, the chunk width at 48, the
elements' count at 56. An empty chunk traps (`ud2`): the precondition keeps every task's chunk whole (`full`).

Every block is `num_ntts * 2^R` words and `out` `2^R` digests (`R` a parameter: `transform` gives every block the same
shape). The precondition: the stack (`K`: the task's frame, `transform_block`'s window below it) data memory, not
wrapping, apart from the registry, aligned as at a call; DF clear; every live block ending below `2^64`; every
range the task reads (`Ap`: the closure, `num_ntts`, `split`, the elements, `self`, the twiddle rows of layers
`split..split + R`, `butterfly`'s table, `done`'s data and vtable, the hasher, `hash_many`'s tables) data memory, not
wrapping, apart from the stack, the registry and every block and `out` of the range; the blocks and `out`s data
memory, not wrapping, apart from the stack, the registry and each other; `transform_block`'s facts on `done` and the
hasher (`TfB.Pre`).

The postcondition: task `t`'s block is `tic` of layers `split..split + R` at index `t` over the entry's block (`TT`);
its digest `i` the first four lanes of `LeafHasher::hash` of row `i` of the final block; every byte outside the
range's blocks and `out`s, the stack below the return address, the registry and bytes not data memory at the entry as
it was; a registry clause `L` (`LvOk`): kept or gone (`Post`, as `TfB.Post` gives) or kept (`PostK`, `RegKept`, from
`TfB.PostK`, what a dispatch task that allocates must give); the callee-saved registers kept.
-/

namespace X86.Pilot.NC27

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.TransformCache X86.Pilot.LeafHash
open X86.Pilot.HashManyCall (Tabs TabsAp)
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

/-- The arguments: the closure, the range. -/
def envOf (m : MachineData) : BitVec 64 := reg m .rdi
def sOf (m : MachineData) : Nat := (reg m .rsi).toNat
def eOf (m : MachineData) : Nat := (reg m .rdx).toNat
abbrev ea (m : MachineData) (o : Nat) : BitVec 64 := envOf m + BitVec.ofNat 64 o
/-- The captures. -/
def selfP (m : MachineData) : BitVec 64 := word m.dmem (envOf m)
def nnP (m : MachineData) : BitVec 64 := word m.dmem (ea m 8)
def spP (m : MachineData) : BitVec 64 := word m.dmem (ea m 16)
def cloP (m : MachineData) : BitVec 64 := word m.dmem (ea m 24)
def vtP (m : MachineData) : BitVec 64 := word m.dmem (ea m 32)
def bkB (m : MachineData) : BitVec 64 := word m.dmem (ea m 40)
def cs (m : MachineData) : Nat := (word m.dmem (ea m 48)).toNat
def tot (m : MachineData) : Nat := (word m.dmem (ea m 56)).toNat
def nn (m : MachineData) : Nat := (word m.dmem (nnP m)).toNat
def spl (m : MachineData) : Nat := (word m.dmem (spP m)).toNat
/-- The hasher `done` holds. -/
def hsP (m : MachineData) : BitVec 64 := word m.dmem (cloP m)
/-- Word `o` of element `k`. -/
def ek (m : MachineData) (k o : Nat) : BitVec 64 := bkB m + BitVec.ofNat 64 (32 * k + o)
/-- Task `t`'s block and `out`, and their lengths' words. -/
def bT (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (ek m (cs m * t) 0)
def blW (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (ek m (cs m * t) 8)
def oT (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (ek m (cs m * t) 16)
def olW (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (ek m (cs m * t) 24)
/-- A block's words and `out`'s bytes. -/
def bN (m : MachineData) (R : Nat) : Nat := nn m * 2 ^ R
def oN (R : Nat) : Nat := 32 * 2 ^ R

/-- The twiddles; task `t`'s block at the end. -/
def tw (m : MachineData) : Nat → BitVec 64 → BitVec 64 := twv m.dmem (selfP m)
def TT (m : MachineData) (R t : Nat) : Nat → BitVec 64 :=
  tic (tw m) (nn m) R (spl m) (BitVec.ofNat 64 t) (fun i => word m.dmem (bT m t + BitVec.ofNat 64 (8 * i)))

/-- The frame: from `transform_block`'s return address up. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 128

/-- The caller's words: the pushes and the return address, from `B`. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(80, reg m .rbx), (88, reg m .r12), (96, reg m .r13), (104, reg m .r14), (112, reg m .r15), (120, reg m .rbp),
    (128, word m.dmem (rspOf m))]

/-- A byte of tasks `[lo, hi)`'s blocks or `out`s. -/
def InBO (m : MachineData) (R lo hi : Nat) (q : BitVec 64) : Prop :=
  ∃ t, lo ≤ t ∧ t < hi ∧ (InRange (bT m t) (8 * bN m R) q ∨ InRange (oT m t) (oN R) q)

section
variable [AllocModel] [XHostV]

/-- `transform_block`'s stack below its return address. -/
def wsz (R : Nat) : Nat := 176 * R + stack + 8192
/-- The stack: `transform_block`'s window, then the task's frame, below the return address. -/
def K (R : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (wsz R + 128)

/-- A range the task reads: data memory, not wrapping, apart from the stack, the registry and the range's blocks and
`out`s. -/
structure Ap (R : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  ks : Apart a n (K R m) (wsz R + 136)
  g : Apart a n base size
  b : ∀ t, sOf m ≤ t → t < eOf m → Apart a n (bT m t) (8 * bN m R)
  o : ∀ t, sOf m ≤ t → t < eOf m → Apart a n (oT m t) (oN R)

/-- A block or `out` of the range: data memory, not wrapping, apart from the stack, the registry and the tables. -/
structure Wd (R : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  ks : Apart a n (K R m) (wsz R + 136)
  g : Apart a n base size
  tb : TabsAp a n

/-- The precondition. -/
structure Pre (R : Nat) (m : MachineData) : Prop where
  kLo : wsz R + 128 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (K R m) (wsz R + 136)
  kNw : NoWrap (K R m) (wsz R + 136)
  kG : Apart (K R m) (wsz R + 136) base size
  df : m.df = false
  top : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64
  env : Ap R m (envOf m) 64
  nnA : Ap R m (nnP m) 8
  spA : Ap R m (spP m) 8
  bn : Apart (bkB m) (32 * tot m) (nnP m) 8
  bs : Apart (bkB m) (32 * tot m) (spP m) 8
  ns : Apart (nnP m) 8 (spP m) 8
  cs0 : 0 < cs m
  full : cs m * eOf m ≤ tot m
  bk : Ap R m (bkB m) (32 * tot m)
  nn1 : 1 ≤ nn m
  lenLt : bN m R < 2 ^ 60
  o63 : oN R < 2 ^ 63
  bl : ∀ t, sOf m ≤ t → t < eOf m → (blW m t).toNat = bN m R
  ol : ∀ t, sOf m ≤ t → t < eOf m → (olW m t).toNat = 2 ^ R
  blk : ∀ t, sOf m ≤ t → t < eOf m → Wd R m (bT m t) (8 * bN m R)
  out : ∀ t, sOf m ≤ t → t < eOf m → Wd R m (oT m t) (oN R)
  bo : ∀ t t', sOf m ≤ t → t < eOf m → sOf m ≤ t' → t' < eOf m →
    Apart (bT m t) (8 * bN m R) (oT m t') (oN R)
  bb : ∀ t t', sOf m ≤ t → t < eOf m → sOf m ≤ t' → t' < eOf m → t ≠ t' →
    Apart (bT m t) (8 * bN m R) (bT m t') (8 * bN m R)
  oo : ∀ t t', sOf m ≤ t → t < eOf m → sOf m ≤ t' → t' < eOf m → t ≠ t' →
    Apart (oT m t) (oN R) (oT m t') (oN R)
  self : Ap R m (selfP m) 32
  rows : ∀ j < R, Ap R m (rowAt m.dmem (selfP m) (spl m + j)) (8 * (spl m + j))
  rowSt : ∀ j < R, (startAt m.dmem (selfP m) (spl m + j)).toNat ≤
    (word m.dmem (selfP m + BitVec.ofNat 64 16)).toNat
  rowLy : ∀ j < R, spl m + j ≤
    (word m.dmem (selfP m + BitVec.ofNat 64 16) - startAt m.dmem (selfP m) (spl m + j)).toNat
  tb : Ap R m tbl 16
  g0 : word m.dmem tbl = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  clo : Ap R m (cloP m) 8
  vt : Ap R m (vtP m) 48
  vcl : word m.dmem (vtP m + 40#64) = (Labels.label TfB.clL).toBitVec
  hs : Ap R m (hsP m) 216
  rb : rbOf m.dmem (hsP m) = 8 * nn m
  rbI : rbOf m.dmem (hsP m) ≤ imOf m.dmem (hsP m)
  l63 : imOf m.dmem (hsP m) * 2 ^ R < 2 ^ 63
  tabs : Tabs m.dmem
  tK : TabsAp (K R m) (wsz R + 136)
  tG : TabsAp base size

/-- What tasks `[s, t)` may write: their blocks and `out`s, the stack below the return address, the registry, bytes
not data memory at the entry. -/
def Wr (R : Nat) (m : MachineData) (t : Nat) (q : BitVec 64) : Prop :=
  InBO m R (sOf m) t q ∨ InRange (K R m) (wsz R + 128) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- Tasks `[s, t)` done: their blocks transformed, their digests the final rows'. -/
def Done (R : Nat) (m : MachineData) (d : DataMem) (t : Nat) : Prop :=
  ∀ t', sOf m ≤ t' → t' < t → (∀ i < bN m R, word d (bT m t' + BitVec.ofNat 64 (8 * i)) = TT m R t' i) ∧
    ∀ i < 2 ^ R, ∀ j < 4, word d (oT m t' + BitVec.ofNat 64 (32 * i + 8 * j)) =
      (X86.Model.Keccak.lane (leafH d (hsP m) (bT m t') i) j).toBitVec

/-- The registry's entries at the entry's data memory kept or gone. -/
def LiveKG (m m' : MachineData) : Prop :=
  ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q ∨ live m'.dmem q = none

/-- A registry clause the task carries: true at the entry, kept by every write outside the registry. -/
structure LvOk (L : MachineData → MachineData → Prop) : Prop where
  refl : ∀ m, L m m
  congr : ∀ {m d d' : MachineData}, L m d → live d'.dmem = live d.dmem → L m d'

omit [XHostV] in
theorem lvOk_kg : LvOk LiveKG := ⟨fun _ _ _ => .inl rfl, fun h e q hq => by rw [e]; exact h q hq⟩
omit [XHostV] in
theorem lvOk_kept : LvOk RegKept := ⟨fun _ _ _ => rfl, fun h e q hq => by rw [e]; exact h q hq⟩

/-- The postcondition, with the registry clause `L`. -/
def PostL (L : MachineData → MachineData → Prop) (R : Nat) (m m' : MachineData) : Prop :=
  Done R m m'.dmem (eOf m) ∧ SameOutside m.dmem m'.dmem (Wr R m (eOf m)) ∧ L m m' ∧ Saved m m'

/-- The postcondition: the registry's entries kept or gone. -/
def Post (R : Nat) : MachineData → MachineData → Prop := PostL LiveKG R

/-- The postcondition: the registry's entries kept. -/
def PostK (R : Nat) : MachineData → MachineData → Prop := PostL RegKept R

def Ret (L : MachineData → MachineData → Prop) (R : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostL L R m st.data

/-- The loop's head with tasks `[s, t)` done. -/
structure Hd (L : MachineData → MachineData → Prop) (R k : Nat) (m : MachineData) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 32)
  lo : sOf m ≤ t
  lt : t < eOf m
  rax : reg st.data .rax = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tot m - cs m * t)
  r13 : reg st.data .r13 = ek m (cs m * t) 24
  r14 : reg st.data .r14 = vtP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cs m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (32 * cs m)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 40
  w40 : word st.data.dmem (B m + BitVec.ofNat 64 40) = cloP m
  w48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = spP m
  w56 : word st.data.dmem (B m + BitVec.ofNat 64 56) = nnP m
  w64 : word st.data.dmem (B m + BitVec.ofNat 64 64) = selfP m
  w72 : word st.data.dmem (B m + BitVec.ofNat 64 72) = reg m .rdx
  cf : CallFrame m (B m) (ws m) st.data
  done : Done R m st.data.dmem t
  fr : SameOutside m.dmem st.data.dmem (Wr R m t)
  lv : L m st.data

/-- Back from task `t`'s `transform_block` at directive 52. -/
structure AtB (L : MachineData → MachineData → Prop) (R k : Nat) (m : MachineData) (t : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 52)
  lo : sOf m ≤ t
  lt : t < eOf m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (t + 1)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tot m - cs m * t)
  r13 : reg st.data .r13 = ek m (cs m * t) 24
  r14 : reg st.data .r14 = vtP m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cs m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (32 * cs m)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  w40 : word st.data.dmem (B m + BitVec.ofNat 64 40) = cloP m
  w48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = spP m
  w56 : word st.data.dmem (B m + BitVec.ofNat 64 56) = nnP m
  w64 : word st.data.dmem (B m + BitVec.ofNat 64 64) = selfP m
  w72 : word st.data.dmem (B m + BitVec.ofNat 64 72) = reg m .rdx
  cf : CallFrame m (B m) (ws m) st.data
  done : Done R m st.data.dmem (t + 1)
  fr : SameOutside m.dmem st.data.dmem (Wr R m (t + 1))
  lv : L m st.data

end

end

end X86.Pilot.NC27
