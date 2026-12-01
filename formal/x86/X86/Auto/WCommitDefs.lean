module

public import X86.Auto.ViewFn
public import X86.Auto.ViewCall
public import X86.Pilot.SOCS0Post
public import X86.Pilot.Amb

/-!
# `stable_pcs::whir::commit`: the contract as views

`commit(message, log_n, log_inv_rate)` (`Whir_commit_5f76cc46`; sret RDI, RSI and RDX the message, RCX `log_n`, R8
`log_inv_rate`) is `commit_words(message, n_lanes, 64, log_rows + log_inv_rate, log_inv_rate, true)` with
`log_rows = log_n - 6` and `n_lanes = len >> log_rows`, after its four asserts. `PreV`: the window `SX + 1160` bytes
below the return address with it, and `out` (64 bytes, the `ProverData`) owned; the message and the tables
`commit_words` reads read-only (`Sep`); the arguments' shape (`7 <= log_n`, `1 <= log_inv_rate`, `len = n_lanes *
2^log_rows`, `1 <= n_lanes <= 64`) and `commit_words`' size bound (`bnd`, which excludes the allocation traps); the
tables' bytes; the loaded image apart from what is written. `PostV`: `out` the `ProverData` of `argsC` (`ResC`), only
the window, `out`, the registry and bytes that were not data memory written, `Saved`, the registry's entries at data
bytes kept (`commit_words`' `CWPost0`, which `stack_open::commit` asks).
-/

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.WhirCommit (Args Blk LevelAt)
open X86.Pilot.HashManyCall (Tabs)
open X86.Pilot.KeccakF (tbl rcL)
open X86.Pilot.PermuteAvx2 (m0L m1L)
open X86.Pilot.HashMany (endL)

@[expose] public section

section
variable [XHostV] [AllocModel] {m : MachineData}

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def msgP (m : MachineData) : BitVec 64 := reg m .rsi
def lenOf (m : MachineData) : Nat := (reg m .rdx).toNat
def lnOf (m : MachineData) : Nat := (reg m .rcx).toNat
def lirOf (m : MachineData) : Nat := (reg m .r8).toNat
/-- `n_lanes = len >> (log_n - 6)`. -/
def nl (m : MachineData) : Nat := lenOf m / 2 ^ (lnOf m - 6)

/-- The window's base: `commit_words`' `SX + 1128` bytes, its return address and arguments, the pad. -/
def Wc (SX : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (1160 + SX)

/-- The owned cells: the window with the return slot, `out`. -/
def own (SX : Nat) (m : MachineData) : List Rng := [(Wc SX m, 1168 + SX), (outP m, 64)]

/-- The read-only cells: the message, the tables. -/
def ro (m : MachineData) : List Rng :=
  [(msgP m, 8 * lenOf m), (tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32), (tbl endL, 8), (F64Inv.T, 128),
    (tbl X86.Pilot.WhirCommit.zsL, 200)]

/-- `commit_words`' arguments as values. -/
def argsC (m : MachineData) : Args where
  rw := nl m
  lw := 64
  ld := lnOf m - 6 + lirOf m
  lir := lirOf m
  ml := lenOf m
  msg := fun i => word m.dmem (msgP m + BitVec.ofNat 64 (8 * i))
  lm := true

/-- The image apart from the window, the registry and `out`. -/
def ImgSepC (SX : Nat) (m : MachineData) : Prop :=
  X86.Code.image.All fun l ds _ => ∀ i < usizes ds,
    ¬(InRange (Wc SX m) (1168 + SX) ((Labels.label l).toBitVec + BitVec.ofNat 64 i) ∨
      InRange base size ((Labels.label l).toBitVec + BitVec.ofNat 64 i) ∨
      InRange (outP m) 64 ((Labels.label l).toBitVec + BitVec.ofNat 64 i))

/-- **The precondition as views.** -/
structure PreV (SX : Nat) (m : MachineData) : Prop where
  sep : Sep m.dmem (own SX m) (ro m)
  sp : 1160 + SX ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  ln7 : 7 ≤ lnOf m
  lir1 : 1 ≤ lirOf m
  nl1 : 1 ≤ nl m
  nl64 : nl m ≤ 64
  ml : lenOf m = nl m * 2 ^ (lnOf m - 6)
  bnd : 64 * 64 * 2 ^ (lnOf m - 6 + lirOf m) < 2 ^ 63
  tabs : Tabs m.dmem
  ivAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  zAt : BytesAt m.dmem (tbl X86.Pilot.WhirCommit.zsL) (List.replicate 200 0)
  img : X86.Code.ImageLoaded m
  imgSep : ImgSepC SX m

/-- `out`'s words (`commit_words`' `Res`, over `commit`'s arguments). -/
structure ResC (a : Args) (out rcx r8 : BitVec 64) (d0 d : DataMem) : Prop where
  cap : word d out = BitVec.ofNat 64 a.cwCap
  len : word d (out + BitVec.ofNat 64 16) = BitVec.ofNat 64 a.cwLen
  nlv : word d (out + BitVec.ofNat 64 40) = BitVec.ofNat 64 (a.ld + 1)
  rw : word d (out + BitVec.ofNat 64 48) = rcx
  lw : word d (out + BitVec.ofNat 64 56) = r8
  cwB : Blk d0 d (word d (out + BitVec.ofNat 64 8)) (8 * a.cwCap)
  cw : ∀ i < a.cwLen, word d (word d (out + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * i)) = a.cwM i
  lcap : a.ld + 1 ≤ (word d (out + BitVec.ofNat 64 24)).toNat
  lvB : Blk d0 d (word d (out + BitVec.ofNat 64 32)) (24 * (word d (out + BitVec.ofNat 64 24)).toNat)
  lv : ∀ k ≤ a.ld, LevelAt a d0 d (word d (out + BitVec.ofNat 64 32)) k

/-- **What `commit` leaves of memory** apart from `out`'s words: the window, `out`, the registry and bytes that were
not data memory written; the registry's entries at data bytes kept, its invariant. -/
def Mem (SX : Nat) (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d (fun q => InRange (outP m) 64 q ∨ InRange (Wc SX m) (1160 + SX) q ∨ InRange base size q ∨
    m.dmem.get? q = none) ∧
  (∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q) ∧ (RegInv m.dmem → RegInv d)

/-- **The postcondition as views.** -/
def PostV (SX : Nat) (m m' : MachineData) : Prop :=
  ResC (argsC m) (outP m) (BitVec.ofNat 64 (nl m)) 64#64 m.dmem m'.dmem ∧ Mem SX m m'.dmem ∧ Saved m m'

/-- The frame written, nothing else. -/
def Wr (SX : Nat) (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d fun a => InRange (Wc SX m) (1160 + SX) a

end

end

end X86.Auto.WCommit
