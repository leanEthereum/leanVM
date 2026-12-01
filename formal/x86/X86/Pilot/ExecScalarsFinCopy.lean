module

public import X86.Pilot.ExecScalarsFinMax
public import X86.Pilot.ExecScalarsNpot
public import X86.Pilot.ExecScalarsRowDefs

/-!
# `cpu::execute::execute_scalars`: the end's second piece, the `Execution`'s copies (`CopyOk`)

From 1080 (`MxDone`) by `wC`: the trace's counts (`max(max bc, Mem.counts) + 1`) at frame word 904, the pages' and
`unwritten_reads`' headers to the result's words 0 to 24 and 32 to 56, R14 `used.next_power_of_two()` (`npot_eval`),
RBX `used`, then `memcpy(out + 56, Fr + 736, 176)` (the trace). `CpAt` (1111) keeps the machine at 1080 (`MxDone`,
where `Body` holds) and what changed since: the callees' window, the counts word, the result's 248 bytes (`OutOk`:
the caller's, data memory at the entry outside the window and the registry).
-/

namespace X86.Pilot.ExecScalarsFinCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsFin X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLoop X86.Pilot.ExecScalarsFinMax
open X86.Pilot.ExecScalarsNpot X86.Pilot.ExecScalarsRow X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

/-- The trace's counts: `max(a, c) + 1` of two `u32`s. -/
theorem cs_eval [Labels] {E : Env} {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (hx : E.regs .rax = BitVec.ofNat 64 a) (hy : E.load 0 416 4 = BitVec.ofNat 64 c) :
    cS.eval E = BitVec.ofNat 64 (max a c + 1) := by
  have e : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := trunc_ofNat ha
  simp only [UnOp.apply] at e
  simp only [cS, Sym.eval, SBool.eval, CmpOp.apply, UnOp.apply, BinOp.apply, low_W64, ext_W64, hx, hy, e]
  have e1 : (low .W32 (BitVec.ofNat 64 a)).toNat = a := by simp [low]; omega
  have e2 : (low .W32 (BitVec.ofNat 64 c)).toNat = c := by simp [low]; omega
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e1, e2] at h
    obtain ⟨h1, h3⟩ := h
    have : a ≠ c := fun h' => h3 (by rw [h'])
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, e1, e2, not_and, Decidable.not_not] at h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    by_cases hc' : a ≤ c
    · omega
    · have h' := h (by omega)
      have := congrArg BitVec.toNat h'
      rw [← e1, ← e2, this] at hc'
      omega

variable [AllocModel] [XHostV]

/-- **The result's bytes**: data memory at the entry, not wrapping, apart from the stack window and the registry. -/
structure OutOk (m : MachineData) : Prop where
  map : Mapped m.dmem (outP m) 248
  nw : NoWrap (outP m) 248
  w : Apart (outP m) 248 (Wn m) nWn
  g : Apart (outP m) 248 base size

section
variable {S : Sem} (GR : GRep S)

/-- **The copy done** (1111), from `st0` at 1080: written since only the callees' window, the trace's counts word and
the result's bytes; the counts `countsOf`; the result's words 0 to 24 and 32 to 56 the pages' and `unwritten_reads`'
headers, its bytes 56 to 232 the trace's (frame 736 to 912); R14 `npow2 used`, RBX `used`, R15 the result. -/
structure CpAt (k : Nat) (m : MachineData) (s : StW S.G) (st0 st : MachineState) : Prop where
  mx : MxDone GR k m s st0
  pc : st.pc = Host.addrOf (k + 1111)
  same : SameOutside st0.data.dmem st.data.dmem fun q =>
    WinM m q ∨ InRange (at' (Fr m) 904) 8 q ∨ InRange (outP m) 248 q
  kept : Kept st0.data.dmem st.data.dmem
  df : st.data.df = st0.data.df
  rsp : rspOf st.data = Fr m
  rbp : reg st.data .rbp = reg st0.data .rbp
  r12 : reg st.data .r12 = BitVec.ofNat 64 s.steps
  r14 : reg st.data .r14 = BitVec.ofNat 64 (npow2 s.mem.used)
  rbx : reg st.data .rbx = BitVec.ofNat 64 s.mem.used
  r15 : reg st.data .r15 = outP m
  w904 : word st.data.dmem (at' (Fr m) 904) = BitVec.ofNat 64 (countsOf S (ctx m) s)
  hdr : ∀ i < 3, word st.data.dmem (at' (outP m) (8 * i)) = word st0.data.dmem (at' (Fr m) (272 + 8 * i)) ∧
    word st.data.dmem (at' (outP m) (32 + 8 * i)) = word st0.data.dmem (at' (Fr m) (376 + 8 * i))
  tr : ∀ j < 176, st.data.dmem.get? (at' (outP m) 56 + BitVec.ofNat 64 j) =
    st.data.dmem.get? (at' (Fr m) 736 + BitVec.ofNat 64 j)

/-- **The copy**: from 1080 to 1111. -/
def CopyOk (k : Nat) : Prop :=
  ∀ m s st, OutOk m → MxDone GR k m s st → Eventually stepX (CpAt GR k m s st) st

end

end

end X86.Pilot.ExecScalarsFinCopy
