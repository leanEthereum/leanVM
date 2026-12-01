module

public import X86.Pilot.LayoutOfKappaKit

/-!
# `cpu::layout::layout_of`: `col_kappas`' cuts (block 42 to block 56)

Relative to the memory `d0` at block 42, what every point keeps (`KFix`): the frame's words, the values
`[0, log_mem, taus]` at 504 (`valW`), every byte outside the frame below the headers, the frame above them, the
registry and bytes fresh at `d0` as at `d0` (`Xk`), the registry's entries at `d0`'s data bytes, the body at `d0`.
The sources' block (`Src`, from `col_kappa_sources`), the kappas' block (`Kb`, from `__rust_alloc`), the kappas
below `j` written (`KsUpTo`). The points: back from `col_kappa_sources` (`A318`), back from `__rust_alloc` (`A327`),
the map's head (`KL`), past the map (`K352`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

/-- The values `col_kappas` reads a source's from: `srcVal` at frame `504 + 8 s`. -/
def valW (m : MachineData) : List (Nat × BitVec 64) :=
  (List.range 8).map fun s => (504 + 8 * s, srcVal (lmOf m) (tauOf m) s)

/-- The kappas below `j` written at `q`. -/
def KsUpTo (d : DataMem) (q : BitVec 64) (ks : List (Option (BitVec 64))) (j : Nat) : Prop :=
  ∀ i (h : i < ks.length), i < j → word d (q + BitVec.ofNat 64 (16 * i)) = (if ks[i].isSome then 1 else 0) ∧
    ∀ v, ks[i] = some v → word d (q + BitVec.ofNat 64 (16 * i + 8)) = v

section
variable [XHostV] [AllocModel]

/-- What the steps after the tables may write, relative to `d0`: the window and frame below the headers, the frame
above them to the pushes, the registry, bytes fresh at `d0`. -/
def Xk (m : MachineData) (d0 : DataMem) (a : BitVec 64) : Prop :=
  InRange (W m) (wN - 664) a ∨ InRange (F m + 344#64) 544 a ∨ InRange base size a ∨ d0.get? a = none

/-- **What every point of `col_kappas` keeps.** -/
structure KFix (m : MachineData) (d0 : DataMem) (st : MachineState) : Prop where
  cf : CallFrame m (F m) (ws m) st.data
  fw : WordsAt st.data.dmem (F m) (fws m)
  fr : SameOutside d0 st.data.dmem (Xk m d0)
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  bd : Body m d0 6
  k0 : Kept m.dmem d0
  kd : Kept d0 st.data.dmem

/-- The sources' `Vec` at frame 144 and its block `blk`: fresh at `d0`, live, `col_kappa_sources`' entries. -/
structure Src (m : MachineData) (d0 : DataMem) (blk : BitVec 64) (d : DataMem) : Prop where
  cap : word d (F m + 144#64) = BitVec.ofNat 64 158
  ptr : word d (F m + 152#64) = blk
  len : word d (F m + 160#64) = BitVec.ofNat 64 158
  ne : blk ≠ 0
  nw : NoWrap blk 3792
  f0 : ∀ i < 3792, d0.get? (blk + BitVec.ofNat 64 i) = none
  map : Mapped d blk 3792
  rg : Apart blk 3792 base size
  lv : live d blk = some 3792
  ent : ∀ j < ColKappa.nColumns, ColKappa.entOk d blk (lbOf m) j

/-- The kappas' block `q`: fresh at `d0` and at the entry, live. -/
structure Kb (m : MachineData) (d0 : DataMem) (q : BitVec 64) (d : DataMem) : Prop where
  ne : q ≠ 0
  nw : NoWrap q (16 * nCols)
  f0 : ∀ i < 16 * nCols, d0.get? (q + BitVec.ofNat 64 i) = none
  map : Mapped d q (16 * nCols)
  rg : Apart q (16 * nCols) base size
  lv : live d q = some (16 * nCols)

/-- **Back from `col_kappa_sources`** (318). -/
structure A318 (k : Nat) (m : MachineData) (d0 : DataMem) (blk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 318)
  rsp : rspOf st.data = F m
  fx : KFix m d0 st
  vw : WordsAt st.data.dmem (F m) (valW m)
  rbx : reg st.data .rbx = F m + 144#64
  src : Src m d0 blk st.data.dmem

/-- **Back from `__rust_alloc`** (327), RAX the kappas' block. -/
structure A327 (k : Nat) (m : MachineData) (d0 : DataMem) (blk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 327)
  rsp : rspOf st.data = F m
  fx : KFix m d0 st
  vw : WordsAt st.data.dmem (F m) (valW m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 158
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * nCols)
  r15 : reg st.data .r15 = blk
  src : Src m d0 blk st.data.dmem
  kb : Kb m d0 (reg st.data .rax) st.data.dmem
  ap : Apart (reg st.data .rax) (16 * nCols) blk 3792

/-- The map at column `j`, before its entry is read. -/
structure KLB (m : MachineData) (d0 : DataMem) (blk q : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  jlt : j < nCols
  rsp : rspOf st.data = F m
  fx : KFix m d0 st
  vw : WordsAt st.data.dmem (F m) (valW m)
  rax : reg st.data .rax = q + BitVec.ofNat 64 (16 * j + 8)
  rcx : reg st.data .rcx = blk + BitVec.ofNat 64 (24 * j + 16)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (nCols - j)
  rbx : reg st.data .rbx = BitVec.ofNat 64 158
  rbp : reg st.data .rbp = q
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * nCols)
  r15 : reg st.data .r15 = blk
  src : Src m d0 blk st.data.dmem
  kb : Kb m d0 q st.data.dmem
  ap : Apart q (16 * nCols) blk 3792
  done : KsUpTo st.data.dmem q (ksOf m) j

/-- **The map's head** (333) at column `j`. -/
def KL (k : Nat) (m : MachineData) (d0 : DataMem) (blk q : BitVec 64) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 333) ∧ KLB m d0 blk q j st

/-- **Past the map** (352). -/
structure K352 (k : Nat) (m : MachineData) (d0 : DataMem) (blk q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 352)
  rsp : rspOf st.data = F m
  fx : KFix m d0 st
  rbx : reg st.data .rbx = BitVec.ofNat 64 158
  rbp : reg st.data .rbp = q
  r14 : reg st.data .r14 = BitVec.ofNat 64 (16 * nCols)
  r15 : reg st.data .r15 = blk
  src : Src m d0 blk st.data.dmem
  kb : Kb m d0 q st.data.dmem
  ap : Apart q (16 * nCols) blk 3792
  done : KsUpTo st.data.dmem q (ksOf m) nCols

end

end

end X86.Pilot.LayoutOf
