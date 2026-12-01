module

public import X86.Pilot.AHxAfModel
public import X86.Pilot.AHxAaNag
public import X86.Pilot.AHxArA
public import X86.Pilot.LogBelowDefs

/-!
# `cpu::execute::apply_hint`, arm 1 (`AllocFrames`): the contract

`RHint::AllocFrames { ptr, size, end, start_inverse, tail }` (`u32`s at `h + 4`, `h + 8`, `h + 12`, `h + 16`;
`start_inverse` the 16 bytes at `h + 24`): `span = k_word_at(m, fp, end, ..)? * start_inverse` in `F64` (`spanB`, as
the binary computes it, from its low word), `n = g.log(span)` (`log_below(span, MAX_CELLS)`), `NotAGPower` when the
span is zero or no power, `cells = size * n + tail` (`OutOfMemory` past `u32`), then `alloc(m, g, &advice.next_free,
fp, ptr, cells)` as a tail call. The postcondition is stated over the calls (`KCall`, `LBCall`, as arm 4); `BP` asks
the callees' preconditions at every call they can be made with, the `GPow`'s bytes and blocks apart from the window.
-/

namespace X86.Pilot.AHxAf

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWit (fpOf)
open X86.Pilot.AHxAr (ptW szW tmA AQ)
open X86.Pilot.AHxAa (Nag)

@[expose] public section

/-- `end`, `tail`, `start_inverse`'s words. -/
def endW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 12) 4
def tlW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 16) 4
def siLo (m : MachineData) : BitVec 64 := word m.dmem (reg m .rdi + BitVec.ofNat 64 24)
def siHi (m : MachineData) : BitVec 64 := word m.dmem (reg m .rdi + BitVec.ofNat 64 32)

/-- `size * n + tail` in `Nat`. -/
def cellsN (m : MachineData) (n : Nat) : Nat := (szW m).toNat * n + (tlW m).toNat

section
variable [AllocModel]

/-- `k_word_at`'s call: RSP `R 208`, the pages, `fp`, `end`; memory the entry's outside the arm's window. -/
structure KCall (m d : MachineData) : Prop where
  rsp : rspOf d = R 208 m
  rdi : reg d .rdi = word m.dmem (reg m .rdx + BitVec.ofNat 64 8)
  rsi : reg d .rsi = word m.dmem (reg m .rdx + BitVec.ofNat 64 16)
  rdx : reg d .rdx = BitVec.ofNat 64 (fpOf m)
  rcx : reg d .rcx = endW m
  so : SameOutside m.dmem d.dmem (WinN N m)
  kp : Kept m.dmem d.dmem
  df : d.df = false

/-- `log_below`'s call after `k_word_at` returned `d1`: the `GPow`, the span, `MAX_CELLS`. -/
structure LBCall (m d1 d : MachineData) : Prop where
  rsp : rspOf d = R 208 m
  rdi : reg d .rdi = reg m .rcx
  rsi : reg d .rsi = spanB (reg d1 .rdx) (siLo m)
  rdx : reg d .rdx = BitVec.ofNat 64 (2 ^ 28)
  so : SameOutside d1.dmem d.dmem (WinN N m)
  kp : Kept d1.dmem d.dmem
  df : d.df = false

variable [XHostV]

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 40
  hNw : NoWrap (reg m .rdi) 40
  fh : Apart (R 216 m) 224 (reg m .rdi) 40
  hM : Apart (reg m .rdi) 40 (reg m .rdx) 24
  mem : MemAt N m (reg m .rdx)
  kp : ∀ d, KCall m d → KWordAt.Pre d
  lb : ∀ d0 d1 d, KCall m d0 → KWordAt.Post d0 d1 → reg d1 .rax = 0 → LBCall m d1 d → LogBelow.Pre d
  sep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN m.dmem (reg m .rcx) q → ¬WinN N m q
  pre : ∀ d0 d1 d2 d3 n, KCall m d0 → KWordAt.Post d0 d1 → reg d1 .rax = 0 → LBCall m d1 d2 →
    LogBelow.Post d2 d3 → LogBelow.resM d2 = some n → cellsN m n < 2 ^ 32 →
    AHxAl.Pre (tmA (withMem m d3.dmem) (ptW m) (BitVec.ofNat 64 (cellsN m n)))

/-- The postcondition: `k_word_at`'s call and return `d1`; its `Err` box passed on; a zero span a `NotAGPower` box
against `d1`; else `log_below`'s call and return `d3`: no power a `NotAGPower` box, `size * n + tail` past `u32`
`OutOfMemory`, else `alloc`'s postcondition from `d3` with that many cells; the callee-saved registers and DF kept. -/
def Q (m m' : MachineData) : Prop :=
  (∃ d0 d1 : MachineData, KCall m d0 ∧ KWordAt.Post d0 d1 ∧
    (reg d1 .rax = 1 → reg m' .rax = reg d1 .rdx ∧ SameOutside d1.dmem m'.dmem (WinN N m) ∧ Kept d1.dmem m'.dmem) ∧
    (reg d1 .rax = 0 → spanB (reg d1 .rdx) (siLo m) = 0 →
      Nag (withMem m d1.dmem) d1.dmem m' (spanB (reg d1 .rdx) (siLo m))) ∧
    (reg d1 .rax = 0 → spanB (reg d1 .rdx) (siLo m) ≠ 0 → ∃ d2 d3 : MachineData, LBCall m d1 d2 ∧
      LogBelow.Post d2 d3 ∧
      (LogBelow.resM d2 = none → Nag (withMem m d3.dmem) d3.dmem m' (spanB (reg d1 .rdx) (siLo m))) ∧
      (∀ n, LogBelow.resM d2 = some n → 2 ^ 32 ≤ cellsN m n →
        ApplyHint.Oom (withMem m d3.dmem) (withMem m d3.dmem) m') ∧
      (∀ n, LogBelow.resM d2 = some n → cellsN m n < 2 ^ 32 →
        AQ (withMem m d3.dmem) (ptW m) (BitVec.ofNat 64 (cellsN m n)) m'))) ∧ Regs m m'

/-- Back from `k_word_at`. -/
structure H395 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 395)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rcx
  rbp : reg st.data .rbp = reg m .rdx
  r12 : reg st.data .r12 = reg m .r8
  r13 : reg st.data .r13 = tlW m
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  cf : CallFrame m (R 208 m) (ApplyHint.ws m) st.data
  w16 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 16) 4 = ptW m
  w24 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 24) 4 = szW m
  w56 : word st.data.dmem (R 208 m + BitVec.ofNat 64 56) = siLo m
  tg : reg st.data .rax = 0 ∨ reg st.data .rax = 1
  ok : reg st.data .rax = 0 → SameOutside m.dmem st.data.dmem (WinN N m)
  call : ∃ d, KCall m d ∧ KWordAt.Post d st.data

/-- Back from `log_below`. -/
structure H423 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 423)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rcx
  rbp : reg st.data .rbp = reg m .rdx
  r12 : reg st.data .r12 = reg m .r8
  r13 : reg st.data .r13 = tlW m
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  ws : WordsAt st.data.dmem (R 208 m) (ApplyHint.ws m)
  w16 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 16) 4 = ptW m
  w24 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 24) 4 = szW m
  wmp : Mapped st.data.dmem (W 224 m) (stack + 232)
  df : st.data.df = false
  call : ∃ d0 d1 d2, KCall m d0 ∧ KWordAt.Post d0 d1 ∧ reg d1 .rax = 0 ∧ spanB (reg d1 .rdx) (siLo m) ≠ 0 ∧
    LBCall m d1 d2 ∧ LogBelow.Post d2 st.data ∧ reg st.data .r15 = spanB (reg d1 .rdx) (siLo m)

end

end

end X86.Pilot.AHxAf
