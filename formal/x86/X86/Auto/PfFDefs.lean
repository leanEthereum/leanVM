module

public import X86.Auto.HintsPushV
public import X86.Auto.ThSV
public import X86.Pilot.NewCall0XPacked
public import X86.Pilot.NewCall0SBytes

/-!
# `keccak256::path_fold` of leanSPHINCS's `fors_recover` with the hint pusher: the contract

`path_fold(leaf, s, path, &mut visit, node)` (`Keccak256_path_fold_ec9af614`) for one FORS tree of
`lean_sphincs_hints`: ten turns, each pushing the two children onto stream `sp_fors_nodes`
(`hints.push("sp_fors_nodes", ordered(pair))`) and hashing them into the next node (`fors_node`: `th(pk_seed,
fors_node_adrs(idx, c, z, j), l | r)`). The registers: the output at RDI, the leaf's block at RSI (the accumulator
`th` writes), `s` at RDX, the path (ten digests) at RCX, the hints at R8 (the `visit` closure), the `node` closure at
R9 (`&pk_seed`, `&idx`, `&c`). The contract is over the hints' views (`HintsV`): the stack (the callees' windows, the
frame, the return address), the leaf's block, the output, the hints' header, the closure, the path and the closure's
three targets owned (apart); the stream's name and the round constants read-only.
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.ThS (thS)
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.MallocKit (W)

@[expose] public section

/-- The stream's name, `sp_fors_nodes`. -/
def spNodes : List UInt8 := [115, 112, 95, 102, 111, 114, 115, 95, 110, 111, 100, 101, 115]

/-- `fors_node_adrs(idx, c, z, j)`: layer 0, tree `idx >> 8`, type `FORS_TREE` (3), key pair `idx & 255`, height
`z`, index `(c << (10 - z)) + j` as a `u32`. -/
def adrsF (idx c z j : Nat) : List UInt8 :=
  X86.Pilot.NewCall0SModel.adrs 0 (idx / 256) 3 (idx % 256) z (c * 2 ^ (10 - z) + j)

/-- `fors_node`: `th(pk_seed, fors_node_adrs(idx, c, z, j), l | r)`. -/
def nodeF (pk : List UInt8) (idx c z j : Nat) (p : Dg × Dg) : Dg := thS pk (adrsF idx c z j) (dgB p.1 ++ dgB p.2)

/-- The children at turn `z`: bit `z` of `s` says whether the node is the right child. -/
def pairF (s z : Nat) (cur sib : Dg) : Dg × Dg := if s.testBit z then (sib, cur) else (cur, sib)

/-- The fold over the first `z` path entries. -/
def foldF (pk : List UInt8) (idx c s : Nat) (sib : Nat → Dg) (leaf : Dg) : Nat → Dg
  | 0 => leaf
  | z + 1 => nodeF pk idx c (z + 1) (s >>> (z + 1)) (pairF s z (foldF pk idx c s sib leaf z) (sib z))

/-- A digest as an `F128` (`pack_16_bytes`): its high word first. -/
def dgV (x : Dg) : BitVec 128 := x.2 ++ x.1

/-- `ordered(pair)`: the two children as elements. -/
def entryF (p : Dg × Dg) : List (BitVec 128) := [dgV p.1, dgV p.2]

/-- The streams after the first `z` turns. -/
def hintsF (hs : List Strm) (pk : List UInt8) (idx c s : Nat) (sib : Nat → Dg) (leaf : Dg) : Nat → List Strm
  | 0 => hs
  | z + 1 => hPush (hintsF hs pk idx c s sib leaf z) spNodes
      (entryF (pairF s z (foldF pk idx c s sib leaf z) (sib z)))

/-- The streams' slack after `z` turns. -/
theorem fit_hintsF {hs : List Strm} (h : NewCall0XPacked.Fit 10 hs) (pk : List UInt8) (idx c s : Nat)
    (sib : Nat → Dg) (leaf : Dg) : ∀ z ≤ 10, NewCall0XPacked.Fit (10 - z) (hintsF hs pk idx c s sib leaf z)
  | 0, _ => h
  | z + 1, hz => NewCall0XPacked.fit_push (by
      rw [show 10 - (z + 1) + 1 = 10 - z by omega]
      exact fit_hintsF h pk idx c s sib leaf z (by omega)) _ _

/-- `Hints::push`'s bounds at turn `z < 10`. -/
theorem push_fit {hs : List Strm} (h : NewCall0XPacked.Fit 10 hs) (pk : List UInt8) (idx c s : Nat)
    (sib : Nat → Dg) (leaf : Dg) {z : Nat} (hz : z < 10) :
    (hintsF hs pk idx c s sib leaf z).length < 2 ^ 32 ∧
      ∀ t ∈ hintsF hs pk idx c s sib leaf z, t.2.length < 2 ^ 32 :=
  let f := fit_hintsF h pk idx c s sib leaf z (by omega)
  ⟨by have := f.1; omega, fun t ht => by have := f.2 t ht; omega⟩

section
variable [XHostV] [AllocModel]

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def curOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def pathOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def hOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8
def envOf (m : MachineData) : BitVec 64 := m.regs.get64 .r9
def pkP (m : MachineData) : BitVec 64 := word m.dmem (envOf m)
def idxP (m : MachineData) : BitVec 64 := word m.dmem (envOf m + BitVec.ofNat 64 8)
def cP (m : MachineData) : BitVec 64 := word m.dmem (envOf m + BitVec.ofNat 64 16)

/-- The stream name's address in the image. -/
def nmA : BitVec 64 := (Labels.label ".Lanon.07933720fe02").toBitVec

/-- The stack below the return address: the callees' window (`th`'s and `Hints::push`'s 1088 bytes and the
allocator's) and the frame (224 bytes with the calls' return slot). -/
abbrev FR : Nat := 1312

/-- The owned cells: the stack with the return address, the leaf's block, the output, the hints' header; then the
closure, the path, the seed, `idx` and `c`, which the function only reads but its cuts hold as regions and heap
ranges (pairwise apart); `PostV`'s frame keeps them. A caller holding one of them read-only (`fors_recover`'s shared
`pk_seed`) must own it, apart from its other cells, to call this contract. -/
def own (m : MachineData) : List Rng :=
  [(W FR m, stack + FR + 8), (curOf m, 16), (outOf m, 16), (hOf m, 24), (envOf m, 24), (pathOf m, 160),
    (pkP m, 16), (idxP m, 8), (cP m, 8)]

/-- The read-only cells: the name, the round constants. -/
def ro (_ : MachineData) : List Rng := [(nmA, 13), (tbl rcL, 192)]

def pkB (m : MachineData) : List UInt8 := bytesOf m.dmem (pkP m) 16
def idxOf (m : MachineData) : Nat := (word m.dmem (idxP m)).toNat
def cOf (m : MachineData) : Nat := (word m.dmem (cP m)).toNat
def leafOf (m : MachineData) : Dg := dgAt m.dmem (curOf m)
def sibOf (m : MachineData) (i : Nat) : Dg := dgAt m.dmem (pathOf m + BitVec.ofNat 64 (16 * i))
def rootOf (m : MachineData) : Dg := foldF (pkB m) (idxOf m) (cOf m) (sOf m) (sibOf m) (leafOf m) 10
def hintsOf (hs : List Strm) (m : MachineData) : List Strm :=
  hintsF hs (pkB m) (idxOf m) (cOf m) (sOf m) (sibOf m) (leafOf m) 10

/-- **The precondition**: the hints at R8 hold `hs`, as views over the cells; the stack and ABI; the name's bytes
and the round constants; the name's address below `2 ^ 32` (`movl $label`); the seed's end an address; the
streams far from overflow. -/
structure PreV (hs : List Strm) (m : MachineData) : Prop where
  hv : HintsV m.dmem (own m) (ro m) (hOf m) hs
  sp : stack + FR ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  nm : bytesOf m.dmem nmA 13 = spNodes
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  pkLt : (pkP m).toNat + 16 < 2 ^ 64
  nmLt : nmA.toNat < 2 ^ 32
  fit : NewCall0XPacked.Fit 10 hs

/-- **The postcondition**: the output is the root; the hints hold the ten entries pushed, moved as `HintsEff` says
(nothing moved in from the caller), the stack (but its return address), the leaf's block and the output written;
the callee-saved registers and DF kept. -/
def PostV (hs : List Strm) (m m' : MachineData) : Prop :=
  dgAt m'.dmem (outOf m) = rootOf m ∧
    HintsEff m.dmem m'.dmem (hOf m) hs (base, 0) [(W FR m, stack + FR), (curOf m, 16), (outOf m, 16)]
      (hintsOf hs m) ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

end

end

end X86.Auto.PfF
