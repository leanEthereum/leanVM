module

public import X86.Pilot.NC13Walks
public import X86.Pilot.GkrMsgModel
public import X86.Pilot.GkrKnown
public import X86.Pilot.SplitEqLanes

/-!
# `gkr::Layer::pass`'s pool task: the model and the contract

`map_collect`'s task over blocks `s..e` (RSI, RDX) of `fold_reduce` over `map_reduce_chunks_mut`'s chunks
(`Layer::pass`, `crates/stable_prover/lean_vm_core/src/gkr.rs`). Block `b` folds the tasks `block(b, n, blocks)`
into `[[F128; 4]; 3]` from zero and writes it at `out + 192 b`. A task takes chunk `task` of each tree's spare buffer
(`Chunks::get`, empty past the count) and, group of 64 values by group, pads it with ones when it lies past the rows or
in `ones` (`known`), else with `r` folds the rows into it (`fold_rows`) and with `eq` adds the group's message
(`add_message` at `eq.lanes(k)`), or without `r` adds the messages of the two half groups of rows not in `ones`. Each
tree's `[Acc8; 4]` is summed (`Acc8::sum`: the eight elements' unreduced products XORed, then `red64`) into its
messages.

The closure (RDI): `&n` (8), `&blocks` (16), the fold's environment (24: the views, then `Layer::pass`'s closure), the
output (32). `pass`'s closure: `&trees` (0), `&chunk` (8), `&span` (16), `&r` (24: an `Option<F128x8>`, its tag byte
at 0 and value at 32), `&eq` (32: null for `None`).
-/

namespace X86.Pilot.NC13Model

open X86.Sym X86.Pilot.GkrMsgModel
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-! ## The closure -/

def clP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Word `o` at `p`. -/
def at8 (m : MachineData) (p : BitVec 64) (o : Nat) : BitVec 64 := word m.dmem (p + BitVec.ofNat 64 o)
def cw (m : MachineData) (o : Nat) : BitVec 64 := at8 m (clP m) o
def nP (m : MachineData) : BitVec 64 := cw m 8
def bP (m : MachineData) : BitVec 64 := cw m 16
def fP (m : MachineData) : BitVec 64 := cw m 24
def outB (m : MachineData) : BitVec 64 := cw m 32
def nT (m : MachineData) : BitVec 64 := at8 m (nP m) 0
def nBl (m : MachineData) : BitVec 64 := at8 m (bP m) 0
def viewsP (m : MachineData) : BitVec 64 := at8 m (fP m) 0
def gP (m : MachineData) : BitVec 64 := at8 m (fP m) 8
def gw (m : MachineData) (o : Nat) : BitVec 64 := at8 m (gP m) o
def treesP (m : MachineData) : BitVec 64 := gw m 0
def chunkP (m : MachineData) : BitVec 64 := gw m 8
def spanP (m : MachineData) : BitVec 64 := gw m 16
def rP (m : MachineData) : BitVec 64 := gw m 24
def eqPP (m : MachineData) : BitVec 64 := gw m 32
def chunkV (m : MachineData) : BitVec 64 := at8 m (chunkP m) 0
def span (m : MachineData) : BitVec 64 := at8 m (spanP m) 0
def eqS (m : MachineData) : BitVec 64 := at8 m (eqPP m) 0
/-- `r` is `Some` when its tag byte is 1 (the binary's test). -/
def rSome (m : MachineData) : Bool := ((m.dmem.get? (rP m)).getD 0) == 1
/-- `r`'s splat: element `e`, word `h`. -/
def rV (m : MachineData) : V8 := fun e h => at8 m (rP m) (32 + 16 * e + 8 * h)

/-! ## The tasks and their chunks -/

/-- `block(b, n, blocks)`'s bounds, the products wrapping as the binary's. -/
def bLo (m : MachineData) (b : Nat) : Nat := (nT m * BitVec.ofNat 64 b / nBl m).toNat
def bHi (m : MachineData) (b : Nat) : Nat := (nT m * BitVec.ofNat 64 (b + 1) / nBl m).toNat
/-- View `t`'s words: base (0), width (8), length (16), count (24). -/
def vw (m : MachineData) (t o : Nat) : BitVec 64 := at8 m (viewsP m) (32 * t + o)
/-- Chunk `task` of tree `t`'s spare buffer: its pointer and length (dangling and empty past the count). -/
def chP (m : MachineData) (t task : Nat) : BitVec 64 :=
  if task < (vw m t 24).toNat then vw m t 0 + ((vw m t 8 * BitVec.ofNat 64 task) <<< 4) else 8
def chRem (m : MachineData) (t task : Nat) : BitVec 64 := vw m t 16 - vw m t 8 * BitVec.ofNat 64 task
def chN (m : MachineData) (t task : Nat) : BitVec 64 :=
  if task < (vw m t 24).toNat then (if vw m t 8 < chRem m t task then vw m t 8 else chRem m t task) else 0
/-- The chunk's whole groups of 64 values. -/
def nGr (m : MachineData) (t task : Nat) : Nat :=
  ((chN m t task <<< 4) &&& BitVec.ofNat 64 (2 ^ 64 - 1024)).toNat / 1024
/-- Group `j`'s address. -/
def grA (m : MachineData) (t task j : Nat) : BitVec 64 := chP m t task + BitVec.ofNat 64 (1024 * j)

/-- Tree `t`'s words: rows' pointer (8) and length (16), `ones`' pointer (32) and length (40). -/
def tw (m : MachineData) (t o : Nat) : BitVec 64 := at8 m (treesP m) (48 * t + o)
def rowsP (m : MachineData) (t : Nat) : BitVec 64 := tw m t 8
def rowsN (m : MachineData) (t : Nat) : BitVec 64 := tw m t 16
def onesP (m : MachineData) (t : Nat) : BitVec 64 := tw m t 32
def onesN (m : MachineData) (t : Nat) : Nat := (tw m t 40).toNat

/-- Group `j`'s index `k = task * chunk + j`. -/
def gK (m : MachineData) (task j : Nat) : BitVec 64 := chunkV m * BitVec.ofNat 64 task + BitVec.ofNat 64 j
/-- The group is padded: past the rows, or its `span` rows in `ones`. -/
def pad (m : MachineData) (t task j : Nat) : Bool :=
  decide (rowsN m t ≤ span m * gK m task j * 4) ||
    GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m)

/-! ## A group's values -/

/-- Fold turn `i`'s lane `e`: the lower row's value (`lo`) at `p`, the upper's 64 bytes on. -/
def loA (m : MachineData) (t task j i e : Nat) : BitVec 64 :=
  rowsP m t + ((span m * gK m task j) <<< 6) +
    BitVec.ofNat 64 (256 * i + (if e < 4 then 16 * e else 128 + 16 * (e - 4)))
def loV (m : MachineData) (t task j i : Nat) : V8 := fun e h => at8 m (loA m t task j i e) (8 * h)
def hiV (m : MachineData) (t task j i : Nat) : V8 := fun e h => at8 m (loA m t task j i e) (64 + 8 * h)
/-- `fold_rows`' output, value `8 i + e`: `lo + r (lo + hi)`. -/
def foldV (m : MachineData) (t task j i : Nat) : V8 :=
  add8 (loV m t task j i) (mul8 (rV m) (add8 (loV m t task j i) (hiV m t task j i)))
/-- The group's word `q` (value `q / 2`, half `q % 2`) after the task. -/
def grpW (m : MachineData) (t task j q : Nat) : BitVec 64 :=
  if pad m t task j then (if q % 2 = 0 then 1 else 0)
  else if rSome m then foldV m t task j (q / 16) (q / 2 % 8) (q % 2)
  else at8 m (grA m t task j) (8 * q)

/-! ## `SplitEq::lanes` -/

def eqW (m : MachineData) (o : Nat) : BitVec 64 := at8 m (eqS m) o
def eqLb (m : MachineData) : Nat := ((m.dmem.get? (eqS m + BitVec.ofNat 64 48)).getD 0).toNat
def eqBlk (m : MachineData) (k : BitVec 64) : Nat := ((k <<< 3).ushiftRight (eqLb m)).toNat
def eqAt (m : MachineData) (k : BitVec 64) : Nat := ((eqW m 16 + BitVec.ofNat 64 (2 ^ 64 - 1)) &&& (k <<< 3)).toNat
/-- `eq.lanes(k)`: `lo[at + e] * hi[block]`, zero past either table. -/
def eqL (m : MachineData) (k : BitVec 64) : V8 := fun e h =>
  if eqBlk m k < (eqW m 40).toNat then
    mulE (if eqAt m k + e < (eqW m 16).toNat then at8 m (eqW m 8) (16 * (eqAt m k + e)) else 0)
      (if eqAt m k + e < (eqW m 16).toNat then at8 m (eqW m 8) (16 * (eqAt m k + e) + 8) else 0)
      (at8 m (eqW m 32) (16 * eqBlk m k)) (at8 m (eqW m 32) (16 * eqBlk m k + 8)) h
  else 0

/-! ## The messages -/

def zA : A8 := fun _ _ _ => 0
/-- Group `j`'s terms added into the tree's `[Acc8; 4]`. -/
def grpAcc (m : MachineData) (t task j c : Nat) : A8 :=
  if pad m t task j || eqS m == 0 then zA
  else if rSome m then
    message (eqL m (gK m task j)) (fun j' e h => grpW m t task j (2 * (8 * e + j') + h)) c
  else
    let half (k : BitVec 64) : A8 :=
      if GkrKnown.known m.dmem (onesP m t) (onesN m t) (k <<< 4) 16 then zA
      else message (eqL m k) (fun j' e h => at8 m (rowsP m t + (k <<< 10)) (16 * (8 * e + j') + 8 * h)) c
    addA (half (gK m task j * 2)) (half (gK m task j * 2 + 1))
/-- Tree `t`'s `acc[c]` after the task's groups. -/
def treeAcc (m : MachineData) (t task c : Nat) : A8 :=
  (List.range (nGr m t task)).foldl (fun a j => addA a (grpAcc m t task j c)) zA
/-- `acc[c].sum()`, word `w`: the elements' halves XORed, then reduced. -/
def accSum (a : A8) (w : Nat) : BitVec 64 :=
  red64 ((List.range 8).foldl (fun x e => x ^^^ a e w 0) 0) ((List.range 8).foldl (fun x e => x ^^^ a e w 1) 0)
/-- Block `b`'s messages: tree `t`, coefficient `c`, word `w`, over its tasks. -/
def blkMsg (m : MachineData) (b t c w : Nat) : BitVec 64 :=
  (List.range' (bLo m b) (bHi m b - bLo m b)).foldl (fun x task => x ^^^ accSum (treeAcc m t task c) w) 0

/-! ## The contract -/

/-- The stack the task and its callees use: 8192 bytes below the return address, which it includes. -/
def Z (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 8192
def retOf (m : MachineData) : BitVec 64 := word m.dmem (rspOf m)

/-- A block's task, a tree and a group of its chunk. -/
def Grp (m : MachineData) (b task t j : Nat) : Prop :=
  sOf m ≤ b ∧ b < eOf m ∧ bLo m b ≤ task ∧ task < bHi m b ∧ t < 3 ∧ j < nGr m t task

/-- What the task's steps may write: the blocks' outputs, their groups, the stack (its return slot included). -/
def Wr (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (outB m + BitVec.ofNat 64 (192 * sOf m)) (192 * (eOf m - sOf m)) p ∨
    (∃ b task t j, Grp m b task t j ∧ InRange (grA m t task j) 1024 p) ∨ InRange (Z m) 8200 p

/-- What the task changes (`Post`'s frame): `Wr` without the return slot, the stack the 8192 bytes below it. -/
def WrP (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (outB m + BitVec.ofNat 64 (192 * sOf m)) (192 * (eOf m - sOf m)) p ∨
    (∃ b task t j, Grp m b task t j ∧ InRange (grA m t task j) 1024 p) ∨ InRange (Z m) 8192 p

section
variable [XHostV]

/-- The read-only objects one walk sees together: the closure's and `pass`'s environments, the views, the trees,
`chunk`, `span`, `r`, `&eq`. -/
def env0 (m : MachineData) : List (BitVec 64 × Nat) :=
  [(clP m, 40), (nP m, 8), (bP m, 8), (fP m, 16), (gP m, 40), (viewsP m, 96), (treesP m, 144), (chunkP m, 8),
    (spanP m, 8), (rP m, 160), (eqPP m, 8)]

/-- The precondition. `span` is 32 and each tree's rows a multiple of 128 values (`pad`), so a fold's and a half
group's bounds checks pass; the chunks of distinct tasks and trees, the outputs, the rows and the stack are apart. -/
structure Pre (m : MachineData) : Prop where
  kLo : 8192 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Z m) 8200
  kNw : NoWrap (Z m) 8200
  df : m.df = false
  eMap : ∀ q ∈ env0 m, Mapped m.dmem q.1 q.2
  eNw : ∀ q ∈ env0 m, NoWrap q.1 q.2
  eAp : (Z m, 8200) :: env0 m |>.Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  rAl : (rP m).toNat % 32 = 0
  bNz : nBl m ≠ 0
  sp : span m = 32
  rowsM : ∀ t < 3, (rowsN m t).toNat % 128 = 0
  rMap : ∀ t < 3, Mapped m.dmem (rowsP m t) (16 * (rowsN m t).toNat)
  rNw : ∀ t < 3, NoWrap (rowsP m t) (16 * (rowsN m t).toNat)
  oMap : ∀ t < 3, Mapped m.dmem (onesP m t) (16 * onesN m t)
  oNw : ∀ t < 3, NoWrap (onesP m t) (16 * onesN m t)
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  t0 : word m.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0
  t1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  outMap : Mapped m.dmem (outB m + BitVec.ofNat 64 (192 * sOf m)) (192 * (eOf m - sOf m))
  outNw : NoWrap (outB m + BitVec.ofNat 64 (192 * sOf m)) (192 * (eOf m - sOf m))
  gMap : ∀ b task t j, Grp m b task t j → Mapped m.dmem (grA m t task j) 1024
  gNw : ∀ b task t j, Grp m b task t j → NoWrap (grA m t task j) 1024
  /-- Every written byte is apart from what is read: the environments, the rows, `ones`, the table, `eq`'s. -/
  wAp : ∀ p, Wr m p → ¬ InRange (Z m) 8200 p → (∀ q ∈ env0 m, ¬ InRange q.1 q.2 p) ∧
    (∀ t < 3, ¬ InRange (rowsP m t) (16 * (rowsN m t).toNat) p ∧ ¬ InRange (onesP m t) (16 * onesN m t) p) ∧
    ¬ InRange AccReduce.T 16 p ∧ (eqS m ≠ 0 → ¬ InRange (eqS m) 56 p)
  /-- Distinct groups, and a group and the outputs, are apart. -/
  gAp : ∀ b task t j b' task' t' j', Grp m b task t j → Grp m b' task' t' j' →
    (task, t, j) ≠ (task', t', j') →
    Apart (grA m t task j) 1024 (grA m t' task' j') 1024
  goAp : ∀ b task t j, Grp m b task t j →
    Apart (grA m t task j) 1024 (outB m + BitVec.ofNat 64 (192 * sOf m)) (192 * (eOf m - sOf m))
  /-- `SplitEq::lanes`' precondition at each `k` the task asks for, over the entry's memory. -/
  eqOk : eqS m ≠ 0 → ∀ b task t j, Grp m b task t j →
    ∀ k ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1],
    eqLb m < 64 ∧ (eqBlk m k < (eqW m 40).toNat → 1 ≤ (eqW m 16).toNat ∧
      Mapped m.dmem (eqW m 32 + BitVec.ofNat 64 (16 * eqBlk m k)) 16 ∧
      NoWrap (eqW m 32 + BitVec.ofNat 64 (16 * eqBlk m k)) 16 ∧
      Mapped m.dmem (eqW m 8 + BitVec.ofNat 64 (16 * eqAt m k)) (16 * min 8 ((eqW m 16).toNat - eqAt m k)) ∧
      NoWrap (eqW m 8 + BitVec.ofNat 64 (16 * eqAt m k)) (16 * min 8 ((eqW m 16).toNat - eqAt m k)))

/-- The postcondition: each block's messages at its output, each group's values as the Rust leaves them, nothing
else changed (`WrP`: the return slot kept), the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ b, sOf m ≤ b → b < eOf m → ∀ t < 3, ∀ c < 4, ∀ w < 2,
    word m'.dmem (outB m + BitVec.ofNat 64 (192 * b + 64 * t + 16 * c + 8 * w)) = blkMsg m b t c w) ∧
  (∀ b task t j, Grp m b task t j → ∀ q < 128, word m'.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
    grpW m t task j q) ∧
  SameOutside m.dmem m'.dmem (WrP m) ∧ Saved m m'

end

end

end X86.Pilot.NC13Model
