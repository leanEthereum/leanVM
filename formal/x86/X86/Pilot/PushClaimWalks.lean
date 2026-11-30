module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Cpu_push_claim_48e1f77e
public meta import X86.Code.F.Cpu_push_claim_48e1f77e
public meta import X86.Sym

/-!
# The walks of `cpu::push_claim`

Region 0 is the frame: 72 bytes up to the return address's end (the call slot at 0, the pushes at 8..64). `wA`: the
pushes and the column's tests, to directive 16 (the placement's offset) or 32 (a `q_keccak` slot); `wD`, `wK`: the
offset (region 1 the placement at `col`, or the placements' first 80 bytes), then the point's length tested, to 54
(empty) or the call to `__rust_alloc`; `wR`: its result tested, the call to `memcpy`; `wM`: to 54; `wG`: the capacity
test (region 1 the claims' header), to 60 or the call to `grow_one`; `wS`: the store (region 2 the slot) and the
return.
-/

namespace X86.Pilot.PushClaimWalks

open X86 X86.Sym X86.Code.F.Cpu_push_claim_48e1f77e

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The placement at `col`: `placements + 16 col`. -/
def elS : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .rcx) (.lit 4))
/-- The slot of the claim pushed: `ptr + 32 len`. -/
def slotS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .r13) (.lit 5))
/-- A `q_keccak` slot's offset. -/
def kOffS : Sym := .bin .add .W64 (.load 1 72 8) (.bin .shl .W64 (.reg .rax) (.reg .rbx))

def SA : SState := init [72] [(.rsp, .ptr 0 64)]
def SD : SState := (init [72, 16] [(.rsp, .ptr 0 8)]).withAlias elS 1 0
def SK : SState := init [72, 80] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]
def SR : SState := init [72] [(.rsp, .ptr 0 8)]
def SG : SState := init [72, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def SS : SState := (init [72, 24, 32] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]).withAlias slotS 2 0

sym_walk wA := run code jumps [16, 32] 0 SA
sym_walk wD := run code jumps [54] 16 SD
sym_walk wK := run code jumps [54] 32 SK
sym_walk wR := run code jumps [] 42 SR
sym_walk wM := run code jumps [54] 49 SR
sym_walk wG := run code jumps [60] 54 SG
sym_walk wS := run code jumps [] 60 SS

def pushes : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

/-- After the pushes: the arguments moved, the writes the pushes. -/
def aOk (S : SState) : Bool :=
  pushes.all (fun p => loadSym S.mem 0 p.2 8 == .reg p.1) && S.reg .rsp == some (.ptr 0 8) &&
    S.reg .rbx == some (.reg .r9) && S.reg .r15 == some (.reg .r8) && S.reg .r14 == some (.reg .rdi) &&
    keeps S [.rsi, .rdx, .r12, .r13, .rbp] && writesWithin S [(0, 8, 64)] && S.regions == [72]

theorem wA_ok : (aOk wA.S0 && wA.S0.reg .rax == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .rcx)) &&
    aOk wA.S1 && keeps wA.S1 [.rcx] && aOk wA.S2 &&
    wA.S2.reg .rax == some (.bin .add .W64 (.reg .rcx) (.lit 18446744073709551535)) && aOk wA.S3 &&
    keeps wA.S3 [.rcx]) = true := by
  decide +kernel

/-- The point's length zero: the dangling pointer, no capacity. -/
def zOk (S : SState) (off : Sym) : Bool :=
  S.reg .rbp == some off && S.reg .r12 == some (.lit 8) && S.reg .r15 == some (.lit 0) &&
    S.reg .rsp == some (.ptr 0 8) && keeps S [.rbx, .r14] && S.mem == []

/-- The call to `__rust_alloc(16 len, 8)`. -/
def rOk (S : SState) (off : Sym) : Bool :=
  S.reg .rbp == some off && S.reg .rdi == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    S.reg .rsi == some (.lit 8) && S.reg .r13 == some (.bin .shl .W64 (.reg .rbx) (.lit 4)) &&
    S.reg .rsp == some (.ptr 0 0) && keeps S [.rbx, .r14, .r15] && loadSym S.mem 0 0 8 == .retAddr &&
    writesWithin S [(0, 0, 8)]

theorem wD_ok : (zOk wD.S0 (.load 1 8 8) && rOk wD.S1 (.load 1 8 8) && wD.S1.regions == [72, 16]) = true := by
  decide +kernel

theorem wK_ok : (zOk wK.S0 kOffS && rOk wK.S1 kOffS && wK.S1.regions == [72, 80]) = true := by
  decide +kernel

theorem wR_ok : (wR.S1.reg .rdi == some (.reg .rax) && wR.S1.reg .rsi == some (.reg .r15) &&
    wR.S1.reg .rdx == some (.reg .r13) && wR.S1.reg .r12 == some (.reg .rax) && wR.S1.reg .rsp == some (.ptr 0 0) &&
    keeps wR.S1 [.rbx, .r13, .r14, .r15, .rbp] && loadSym wR.S1.mem 0 0 8 == .retAddr &&
    writesWithin wR.S1 [(0, 0, 8)] && wR.S1.regions == [72]) = true := by
  decide +kernel

theorem wM_ok : (wM.S0.reg .r15 == some (.reg .rbx) && wM.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wM.S0 [.rbx, .r12, .r14, .rbp] && wM.S0.mem == []) = true := by
  decide +kernel

theorem wG_ok : (wG.S0.reg .r13 == some (.load 1 16 8) && wG.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wG.S0 [.rbx, .r12, .r15, .rbp] && wG.S0.reg .r14 == some (.ptr 1 0) && wG.S0.mem == [] &&
    wG.S1.reg .r13 == some (.load 1 16 8) && wG.S1.reg .rdi == some (.ptr 1 0) && wG.S1.reg .rsp == some (.ptr 0 0) &&
    keeps wG.S1 [.rbx, .r12, .r15, .rbp] && wG.S1.reg .r14 == some (.ptr 1 0) &&
    loadSym wG.S1.mem 0 0 8 == .retAddr && writesWithin wG.S1 [(0, 0, 8)] && wG.S1.regions == [72, 24]) = true := by
  decide +kernel

theorem wS_ok : (popsOk wS.S0 0 pushes && wS.S0.reg .rsp == some (.ptr 0 72) &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym wS.S0.mem 2 0 8 == .reg .r15 &&
    loadSym wS.S0.mem 2 8 8 == .reg .r12 && loadSym wS.S0.mem 2 16 8 == .reg .rbx &&
    loadSym wS.S0.mem 2 24 8 == .reg .rbp && writesWithin wS.S0 [(1, 16, 24), (2, 0, 32)] &&
    wS.S0.regions == [72, 24, 32]) = true := by
  decide +kernel

end

end X86.Pilot.PushClaimWalks
