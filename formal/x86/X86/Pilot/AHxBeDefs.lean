module

public import X86.Pilot.AHxBeWalks
public import X86.Pilot.AHxBdMem
public import X86.Pilot.AHxBdTail

/-!
# `cpu::execute::apply_hint`, arm 10 (`BitDecomposeExp`): the contract

`RHint::BitDecomposeExp { value, bits, nbits }` (arm 9's layout: `value` at `h + 4`, `nbits` at `h + 8`, `bits`' tag
and offset at `h + 12`, `h + 16`): `n = dlog_at(m, g, fp, value, nbits, ..)?`, `base = bits_base(..)?`, then
`put_bits(m, base, nbits, n)` as a tail call. `dlog_at`'s cell is `word_at`'s (`AHxInv.c1`, `AHxInv.vE`); its result
`Dlog.dlogM lo nbits = some (a, j)` is the `u128` `a << 17 | j`. `dlog_at` may write the `GPow`'s box word (`GW`), and
its precondition is asked at every machine it may be called from (`DCall`), as `BitsBase.Pre.lp` does for `log_at`.
A heap destination is arm 9's (`AHxBd.LogQ`) from `dlog_at`'s return, with `HeapE` asked over `dlog_at`'s calls and
returns.
-/

namespace X86.Pilot.AHxBe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Pilot.AHxInv X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)

@[expose] public section

/-- The `GPow`'s box word, which `dlog_at` may write. -/
def GW (m : MachineData) (q : BitVec 64) : Prop := InRange (reg m .rcx + BitVec.ofNat 64 88) 8 q

/-- The `u128` `a << 17 | j`, low and high words. -/
def loN (a : Nat) (j : BitVec 64) : BitVec 64 := (BitVec.ofNat 64 a <<< 17) ||| j
def hiN (a : Nat) : BitVec 64 := BitVec.ofNat 64 a >>> 47

section
variable [AllocModel] [XHostV]

/-- `dlog_at`'s call: RSP `R 240`, the result slot at `R 240 + 104`, the pages, the `GPow`, `fp`, `value`, `nbits`
as its stack argument; memory the entry's outside `R 240`. -/
structure DCall (m d : MachineData) : Prop where
  rsp : rspOf d = R 240 m
  rdi : reg d .rdi = R 240 m + BitVec.ofNat 64 104
  rsi : reg d .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8)
  rdx : reg d .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16)
  rcx : reg d .rcx = reg m .rcx
  r8 : reg d .r8 = BitVec.ofNat 64 (fpOf m)
  r9 : reg d .r9 = valOf m
  nb : word d.dmem (R 240 m + BitVec.ofNat 64 8) = nbW m
  so : SameOutside m.dmem d.dmem (InRange (R 240 m) 248)
  kp : Kept m.dmem d.dmem
  df : d.df = m.df

/-- What a heap destination needs, as `AHxBd.HeapP`, over `dlog_at`'s calls `d0` and returns `d1`; the run defined from
every base below `MAX_CELLS` for the discrete log `(a, j)`. -/
structure HeapE (m : MachineData) : Prop where
  lp : ∀ d0 d1, DCall m d0 → ExecDlogAt.Post d0 d1 → ∀ b, BB m (withMem m d1.dmem) b → ∀ d, BitsBase.AtLog b d →
    BitsBase.LogPre b d
  sep : ∀ d0 d1, DCall m d0 → ExecDlogAt.Post d0 d1 → ∀ q,
    InRange (reg m .rcx) 96 q ∨ GPowN.FrN d1.dmem (reg m .rcx) q →
    ¬InRange (MOf m) 144 q ∧ ¬InMem d1.dmem (MOf m) q ∧ ¬WinN N m q
  fit : ∀ a j, Dlog.dlogM (vE m).1 (nbOf m) = some (a, j) → ∀ K, K + nbOf m ≤ 2 ^ 28 →
    (putsF (fBv (loN a j) (hiN a) K) (memOf m.dmem (MOf m)) (nbOf m)).isSome

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 20
  hNw : NoWrap (reg m .rdi) 20
  fh : Apart (R 240 m) 248 (reg m .rdi) 20
  hM : Apart (reg m .rdi) 20 (MOf m) 144
  heap : (tagW m).toNat = 1 → c1 m < 2 ^ 28 → (vE m).2 = 0 → HeapE m
  mem : MemAt N m (MOf m)
  cell : c1 m < 2 ^ 28 → CellE m
  dl : ∀ d, DCall m d → ExecDlogAt.Pre d
  gw : ∀ q, GW m q → ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q
  gA : Apart (reg m .rcx + BitVec.ofNat 64 88) 8 (R 240 m) 248
  fit : (tagW m).toNat ≠ 1 → c1 m < 2 ^ 28 → (vE m).2 = 0 → ∀ a j, Dlog.dlogM (vE m).1 (nbOf m) = some (a, j) →
    bS m + nbOf m ≤ 2 ^ 28 → (putsF (fBv (loN a j) (hiN a) (bS m)) (memOf m.dmem (MOf m)) (nbOf m)).isSome

/-- A box at `b` with tag `t` the arm's callees made: as `AHxBd.BoxM`, the `GPow`'s box word changed too. -/
def BoxG (m d : MachineData) (b : BitVec 64) (t : Nat) : Prop :=
  ExecDlogAt.BoxD m.dmem d.dmem b t ∧
    SameOutside m.dmem d.dmem (fun q => WinN N m q ∨ GW m q ∨ InRange base size q ∨ m.dmem.get? q = none) ∧
    ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q

/-- The postcondition: `dlog_at`'s boxes (past `MAX_CELLS`, outside `K`, not a `g`-power below `2^nbits`);
for a stack destination `bits_base`'s box past `MAX_CELLS`, else `Ok` and the model's `Mem` after the run of `put_bits`
from `fp + off`; for a heap destination `dlog_at`'s call and return, then `LogQ`; the callee-saved registers and DF
kept. -/
def Q (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ c1 m → BoxG m m' (reg m' .rax) 6) ∧
    (c1 m < 2 ^ 28 → (vE m).2 ≠ 0 → BoxG m m' (reg m' .rax) 2) ∧
    (c1 m < 2 ^ 28 → (vE m).2 = 0 → Dlog.dlogM (vE m).1 (nbOf m) = none → BoxG m m' (reg m' .rax) 3) ∧
    (c1 m < 2 ^ 28 → (vE m).2 = 0 → ∀ a j, Dlog.dlogM (vE m).1 (nbOf m) = some (a, j) →
      ((tagW m).toNat ≠ 1 → (2 ^ 28 < bS m + nbOf m → BoxG m m' (reg m' .rax) 6) ∧
        (bS m + nbOf m ≤ 2 ^ 28 → ∀ mw,
          putsF (fBv (loN a j) (hiN a) (bS m)) (memOf m.dmem (MOf m)) (nbOf m) = some mw →
          reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (MOf m) (fun q => WinN N m q ∨ GW m q) mw)) ∧
      ((tagW m).toNat = 1 → ∃ d0 d1 : MachineData, DCall m d0 ∧ ExecDlogAt.Post d0 d1 ∧
        memOf d1.dmem (MOf m) = memOf m.dmem (MOf m) ∧ LogQ m (withMem m d1.dmem) (loN a j) (hiN a) (nbOf m) m')) ∧
    Regs m m'

def Ret (m : MachineData) (s : MachineState) : Prop := s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data

end

end

end X86.Pilot.AHxBe
