module

public import X86.Auto.PfFZ

/-!
# `fors_recover` of `lean_sphincs_hints`: the contract

`fors_recover(pk_seed, idx, leaves, opening, visit)` (`Fors_fors_recover_532f93ae`): for each of the 24 FORS trees the
leaf `fors_leaf` (`th` of the tree's secret at `(idx, c, 0, leaves[c])`), then `path_fold` of it over the tree's
ten-entry path, `visit` pushing each node's two children onto stream `sp_fors_nodes` of the hints at R9; the root of
tree `c` goes to slot `c` of the roots, and `th` over the 24 roots at `fors_adrs(idx, FORS_ROOTS)` is the key
(`PfF.foldF`, `PfF.hintsF` are one tree's fold and pushes). The registers: the output at RDI, the seed at RSI, `idx`
at RDX, the leaves at RCX (24 words), the opening at R8 (24 trees of 176 bytes: the path, then the secret), the hints at
R9. The contract is over the hints' views (`HintsV`): owned the stack (the callees' windows and the frame), the hints'
header, the output, the seed, the leaves and the opening; read-only the stream's name and the round constants.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.ThS (thS)
open X86.Auto.PfF (foldF hintsF adrsF nmA spNodes)
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.MallocKit (W)

@[expose] public section

section
variable [XHostV] [AllocModel]

def outF (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def pkF (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def idxF (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def lvF (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def opF (m : MachineData) : BitVec 64 := m.regs.get64 .r8
def hF (m : MachineData) : BitVec 64 := m.regs.get64 .r9

/-- The stack below the return address: `path_fold`'s window (1312 bytes below its RSP, with its return slot) and the
frame (560 bytes with the callees' return slot, 8 above its base). -/
abbrev FRF : Nat := 1872

/-- The owned cells: the stack with the return address, the hints' header, the output, the seed, the leaves, the
opening. -/
def own (m : MachineData) : List Rng :=
  [(W FRF m, stack + FRF + 8), (hF m, 24), (outF m, 16), (pkF m, 16), (lvF m, 192), (opF m, 4224)]

/-- The read-only cells: the name, the round constants. -/
def ro (m : MachineData) : List Rng := PfF.ro m

def pkB (m : MachineData) : List UInt8 := bytesOf m.dmem (pkF m) 16

/-- Tree `c`'s leaf index, its secret's bytes, the path entry `z`. -/
def sF (m : MachineData) (c : Nat) : Nat := (word m.dmem (lvF m + BitVec.ofNat 64 (8 * c))).toNat
def secB (m : MachineData) (c : Nat) : List UInt8 := bytesOf m.dmem (opF m + BitVec.ofNat 64 (176 * c + 160)) 16
def sibF (m : MachineData) (c : Nat) (z : Nat) : Dg := dgAt m.dmem (opF m + BitVec.ofNat 64 (176 * c + 16 * z))

/-- Tree `c`'s leaf: `th` of its secret at `(idx, c, 0, s)`. -/
def leafF (m : MachineData) (c : Nat) : Dg := thS (pkB m) (adrsF (idxF m) c 0 (sF m c)) (secB m c)

/-- Tree `c`'s root. -/
def rootF (m : MachineData) (c : Nat) : Dg :=
  foldF (pkB m) (idxF m) c (sF m c) (sibF m c) (leafF m c) 10

/-- The streams after the first `c` trees. -/
def hintsC (hs : List Strm) (m : MachineData) : Nat → List Strm
  | 0 => hs
  | c + 1 => hintsF (hintsC hs m c) (pkB m) (idxF m) c (sF m c) (sibF m c) (leafF m c) 10

/-- The key: `th` of the 24 roots at `fors_adrs(idx, FORS_ROOTS)`. -/
def keyF (m : MachineData) : Dg :=
  thS (pkB m) (X86.Pilot.NewCall0SModel.adrs 0 (idxF m / 256) 4 (idxF m % 256) 0 0)
    ((List.range 24).flatMap fun c => dgB (rootF m c))

/-- **The precondition**: the hints at R9 hold `hs`, as views over the cells; the stack and ABI; the name's bytes and
the round constants; the seed's and the opening's ends and the name's address in range; the streams far from
overflow. -/
structure PreV (hs : List Strm) (m : MachineData) : Prop where
  hv : HintsV m.dmem (own m) (ro m) (hF m) hs
  sp : stack + FRF ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  nm : bytesOf m.dmem nmA 13 = spNodes
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  pkLt : (pkF m).toNat + 16 < 2 ^ 64
  opLt : (opF m).toNat + 4224 < 2 ^ 64
  nmLt : nmA.toNat < 2 ^ 32
  fit : NewCall0XPacked.Fit 240 hs

/-- **The postcondition**: the output is the key; the hints hold the 240 entries pushed, moved as `HintsEff` says
(nothing moved in), the stack (but its return address) and the output written; the callee-saved registers and DF
kept. -/
def PostV (hs : List Strm) (m m' : MachineData) : Prop :=
  dgAt m'.dmem (outF m) = keyF m ∧
    HintsEff m.dmem m'.dmem (hF m) hs (base, 0) [(W FRF m, stack + FRF), (outF m, 16)] (hintsC hs m 24) ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

end

end

end X86.Auto.FRec
