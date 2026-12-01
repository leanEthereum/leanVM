module

public import X86.Pilot.AHxAaWalks
public import X86.Pilot.AHxAaNag
public import X86.Pilot.AHxArA
public import X86.Pilot.LogBelowDefs

/-!
# `cpu::execute::apply_hint`, arm 4 (`AllocArm`): the contract

`RHint::AllocArm { ptr, sel, sizes }` (`ptr`, `sel` the `u32`s at `h + 4`, `h + 8`; `sizes` a `Vec<u32>`, its pointer
at `h + 24`, its length at `h + 32`): `x = k_word_at(m, fp, sel, ..)?`, `k = g.log(x)` (`log_below(x, MAX_CELLS)`),
`cells = sizes[k]`, `NotAGPower` when either is missing, then `alloc(m, g, &advice.next_free, fp, ptr, cells)` as a tail
call. The postcondition is stated over the calls: `k_word_at`'s (`KCall`, its `Err` box passed on), `log_below`'s
(`LBCall`; a missing power or arm boxed by `Nag` against its return), and `alloc`'s postcondition at the jump
(`AHxAr.AQ` from `log_below`'s return). `BP` asks the callees' preconditions at every call they can be made with,
the hint and `sizes` apart from the window, the registry and the `GPow`'s bytes and blocks.
-/

namespace X86.Pilot.AHxAa

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWit (fpOf)
open X86.Pilot.AHxAr (ptW tmA AQ)

@[expose] public section

/-- `sel`, `sizes`' pointer and length. -/
def selW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def spW (m : MachineData) : BitVec 64 := word m.dmem (reg m .rdi + BitVec.ofNat 64 24)
def lenW (m : MachineData) : BitVec 64 := word m.dmem (reg m .rdi + BitVec.ofNat 64 32)

/-- `sizes[k]`. -/
def szAt (m : MachineData) (K : Nat) : BitVec 64 := wordN m.dmem (spW m + BitVec.ofNat 64 (4 * K)) 4

section
variable [AllocModel]

/-- `k_word_at`'s call: RSP `R 208`, the pages, `fp`, `sel`; memory the entry's outside the arm's window. -/
structure KCall (m d : MachineData) : Prop where
  rsp : rspOf d = R 208 m
  rdi : reg d .rdi = word m.dmem (reg m .rdx + BitVec.ofNat 64 8)
  rsi : reg d .rsi = word m.dmem (reg m .rdx + BitVec.ofNat 64 16)
  rdx : reg d .rdx = BitVec.ofNat 64 (fpOf m)
  rcx : reg d .rcx = selW m
  so : SameOutside m.dmem d.dmem (WinN N m)
  kp : Kept m.dmem d.dmem
  df : d.df = false

/-- `log_below`'s call after `k_word_at` returned `d1`: RSP `R 208`, the `GPow`, its word, `MAX_CELLS`; memory
`d1`'s outside the arm's window. -/
structure LBCall (m d1 d : MachineData) : Prop where
  rsp : rspOf d = R 208 m
  rdi : reg d .rdi = reg m .rcx
  rsi : reg d .rsi = reg d1 .rdx
  rdx : reg d .rdx = BitVec.ofNat 64 (2 ^ 28)
  so : SameOutside d1.dmem d.dmem (WinN N m)
  kp : Kept d1.dmem d.dmem
  df : d.df = false

variable [XHostV]

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 40
  hNw : NoWrap (reg m .rdi) 40
  fh : Apart (R 208 m) 216 (reg m .rdi) 40
  hM : Apart (reg m .rdi) 40 (reg m .rdx) 24
  hW : Apart (reg m .rdi) 40 (W N m) (stack + N + 8)
  hG : Apart (reg m .rdi) 40 base size
  mem : MemAt N m (reg m .rdx)
  aMap : Mapped m.dmem (spW m) (4 * (lenW m).toNat)
  aNw : NoWrap (spW m) (4 * (lenW m).toNat)
  aW : Apart (spW m) (4 * (lenW m).toNat) (W N m) (stack + N + 8)
  aG : Apart (spW m) (4 * (lenW m).toNat) base size
  kp : ∀ d, KCall m d → KWordAt.Pre d
  lb : ∀ d0 d1 d, KCall m d0 → KWordAt.Post d0 d1 → reg d1 .rax = 0 → LBCall m d1 d → LogBelow.Pre d
  sep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN m.dmem (reg m .rcx) q →
    ¬WinN N m q ∧ ¬InRange (reg m .rdi) 40 q ∧ ¬InRange (spW m) (4 * (lenW m).toNat) q
  pre : ∀ d0 d1 d2 d3 K, KCall m d0 → KWordAt.Post d0 d1 → reg d1 .rax = 0 → LBCall m d1 d2 →
    LogBelow.Post d2 d3 → LogBelow.resM d2 = some K → K < (lenW m).toNat →
    AHxAl.Pre (tmA (withMem m d3.dmem) (ptW m) (szAt m K))

/-- The postcondition: `k_word_at`'s call and return `d1`; its `Err` box passed on; else `log_below`'s call and
return `d3`: no power or `k` past `sizes` a `Fault::NotAGPower` box with the value against `d3`, else `alloc`'s
postcondition from `d3` with `sizes[k]` cells; the callee-saved registers and DF kept. -/
def Q (m m' : MachineData) : Prop :=
  (∃ d0 d1 : MachineData, KCall m d0 ∧ KWordAt.Post d0 d1 ∧
    (reg d1 .rax = 1 → reg m' .rax = reg d1 .rdx ∧ SameOutside d1.dmem m'.dmem (WinN N m) ∧ Kept d1.dmem m'.dmem) ∧
    (reg d1 .rax = 0 → ∃ d2 d3 : MachineData, LBCall m d1 d2 ∧ LogBelow.Post d2 d3 ∧
      (LogBelow.resM d2 = none → Nag (withMem m d3.dmem) d3.dmem m' (reg d1 .rdx)) ∧
      (∀ K, LogBelow.resM d2 = some K → (lenW m).toNat ≤ K → Nag (withMem m d3.dmem) d3.dmem m' (reg d1 .rdx)) ∧
      (∀ K, LogBelow.resM d2 = some K → K < (lenW m).toNat → AQ (withMem m d3.dmem) (ptW m) (szAt m K) m'))) ∧
    Regs m m'

/-- Back from `k_word_at`. -/
structure H159 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 159)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rcx
  rbp : reg st.data .rbp = reg m .rdx
  r12 : reg st.data .r12 = reg m .r8
  r13 : reg st.data .r13 = reg m .rdi
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  cf : CallFrame m (R 208 m) (ApplyHint.ws m) st.data
  w56 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 56) 4 = ptW m
  tg : reg st.data .rax = 0 ∨ reg st.data .rax = 1
  ok : reg st.data .rax = 0 → SameOutside m.dmem st.data.dmem (WinN N m)
  call : ∃ d, KCall m d ∧ KWordAt.Post d st.data

/-- Back from `log_below`. -/
structure H166 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 166)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rcx
  rbp : reg st.data .rbp = reg m .rdx
  r12 : reg st.data .r12 = reg m .r8
  r13 : reg st.data .r13 = reg m .rdi
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  ws : WordsAt st.data.dmem (R 208 m) (ApplyHint.ws m)
  w56 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 56) 4 = ptW m
  hint : ∀ i < 40, st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)
  arr : ∀ i < 4 * (lenW m).toNat,
    st.data.dmem.get? (spW m + BitVec.ofNat 64 i) = m.dmem.get? (spW m + BitVec.ofNat 64 i)
  wmp : Mapped st.data.dmem (W 224 m) (stack + 232)
  df : st.data.df = false
  call : ∃ d0 d1 d2, KCall m d0 ∧ KWordAt.Post d0 d1 ∧ reg d1 .rax = 0 ∧ LBCall m d1 d2 ∧
    LogBelow.Post d2 st.data ∧ reg st.data .r15 = reg d1 .rdx

end

end

end X86.Pilot.AHxAa
