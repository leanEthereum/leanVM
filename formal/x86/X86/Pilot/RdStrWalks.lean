module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.String_078c388f
public meta import X86.Code.F.String_078c388f
public meta import X86.Sym

/-!
# The walks of `bytes::Reader::string`

Region 0 is the frame: 88 bytes up to the return address's end (the call slot at 0, the string's header at 8, the
pushes at 32..80). `wE`: the entry (region 1 `self`, region 2 `out`), to `None`'s return, the empty string's or the
loop's head (29); `wH`: the head (region 1 the byte read, region 2 `out`), to `None`'s return, `free` (a tail call),
`grow_amortized` or the store (35); `wS`: the store (region 1 `out`, region 2 the slot), to the head or the
string's return; `wG`: back from `grow_amortized`, to the store or its error's trap.
-/

namespace X86.Pilot.RdStrWalks

open X86 X86.Sym X86.Code.F.String_078c388f

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def gaL : Label := "_RNvMs8_NtCsaWpKMZoDXGk_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCsfS5akGJsFWA_8verifier"
def freeL : Label := "free"

def cuts : List Nat := [29, 35]

def SE : SState := ((init [88, 16, 24] [(.rsp, .ptr 0 80)]).withAlias (.reg .rsi) 1 0).withAlias (.reg .rdi) 2 0
def SH : SState := ((init [88, 1, 24] [(.r15, .ptr 0 8), (.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.reg .r13) (.reg .r14)) 1 0).withAlias (.reg .rbx) 2 0
def SS : SState := ((init [88, 24, 1] [(.r15, .ptr 0 8), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .r14)) 2 0
def SG : SState := init [88] [(.r15, .ptr 0 8), (.rsp, .ptr 0 8)]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wH := run code jumps cuts 29 SH
sym_walk wS := run code jumps cuts 35 SS
sym_walk wG := run code jumps cuts 49 SG

def pushes : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]

/-- `n`, the low 32 bits of RDX. -/
def nS : Sym := .un .trunc .W32 (.reg .rdx)
/-- The byte read into BPL. -/
def bS : Sym := .bin .merge .W8 (.reg .rbp) (.un .trunc .W8 (.load 1 0 1))

/-- The entry's writes to `self`: the slice advanced by `n`. -/
def selfOk (S : SState) : Bool :=
  loadSym S.mem 1 0 8 == .bin .add .W64 nS (.load 1 0 8) && loadSym S.mem 1 8 8 == .bin .sub .W64 (.load 1 8 8) nS

theorem wE_ok : (csOk wE.S0 && wE.S0.reg .rsp == some (.ptr 0 88) && loadSym wE.S0.mem 2 0 8 == .lit 0 &&
    loadSym wE.S0.mem 2 8 8 == .lit 1 && loadSym wE.S0.mem 2 16 8 == .lit 0 && selfOk wE.S0 &&
    writesWithin wE.S0 [(0, 8, 80), (1, 0, 16), (2, 0, 24)] && wE.S0.regions == [88, 16, 24] &&
    wE.S1.reg .rax == some (.lit 1) && wE.S1.reg .rbx == some (.reg .rdi) && wE.S1.reg .r12 == some nS &&
    wE.S1.reg .r13 == some (.load 1 0 8) && wE.S1.reg .r14 == some (.lit 0) && wE.S1.reg .r15 == some (.ptr 0 8) &&
    wE.S1.reg .rsp == some (.ptr 0 8) && loadSym wE.S1.mem 0 8 8 == .lit 0 && loadSym wE.S1.mem 0 16 8 == .lit 1 &&
    loadSym wE.S1.mem 0 24 8 == .lit 0 && pushes.all (fun p => loadSym wE.S1.mem 0 p.2 8 == .reg p.1) &&
    selfOk wE.S1 && writesWithin wE.S1 [(0, 8, 80), (1, 0, 16)] && wE.S1.regions == [88, 16, 24] &&
    csOk wE.S2 && wE.S2.reg .rsp == some (.ptr 0 88) && loadSym wE.S2.mem 2 0 8 == .lit 18446744073709551615 &&
    writesWithin wE.S2 [(0, 8, 80), (2, 0, 8)] && wE.S2.regions == [88, 16, 24] &&
    loadSym wE.S2.mem 1 0 8 == .load 1 0 8 && loadSym wE.S2.mem 1 8 8 == .load 1 8 8) = true := by
  decide +kernel

theorem wH_ok : (loadSym wH.S0.mem 2 0 8 == .lit 18446744073709551615 && popsOk wH.S0 0 pushes &&
    wH.S0.reg .rsp == some (.ptr 0 88) && writesWithin wH.S0 [(2, 0, 8)] && wH.S0.regions == [88, 1, 24] &&
    loadSym wH.S1.mem 2 0 8 == .lit 18446744073709551615 && popsOk wH.S1 0 pushes &&
    wH.S1.reg .rsp == some (.ptr 0 80) && wH.S1.reg .rdi == some (.load 0 16 8) && writesWithin wH.S1 [(2, 0, 8)] &&
    wH.S1.regions == [88, 1, 24] &&
    wH.S2.reg .rdi == some (.ptr 0 8) && wH.S2.reg .rsi == some (.reg .r14) && wH.S2.reg .rdx == some (.lit 1) &&
    wH.S2.reg .rcx == some (.lit 1) && wH.S2.reg .r8 == some (.lit 1) && wH.S2.reg .rsp == some (.ptr 0 0) &&
    wH.S2.reg .rbp == some bS && keeps wH.S2 [.rbx, .r12, .r13, .r14] && loadSym wH.S2.mem 0 0 8 == .retAddr &&
    writesWithin wH.S2 [(0, 0, 8)] && wH.S2.regions == [88, 1, 24] &&
    keeps wH.S3 [.rax, .rbx, .r12, .r13, .r14] && wH.S3.reg .rbp == some bS && wH.S3.reg .r15 == some (.ptr 0 8) &&
    wH.S3.reg .rsp == some (.ptr 0 8) && wH.S3.mem == []) = true := by
  decide +kernel

theorem wH_r15 : (wH.S2.reg .r15 == some (.ptr 0 8)) = true := by
  decide +kernel

/-- The store's writes: the length, the byte. -/
def stOk (S : SState) : Bool :=
  loadSym S.mem 0 24 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym S.mem 2 0 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.reg .rbp)) && S.regions == [88, 24, 1]

theorem wS_ok : (stOk wS.S0 && writesWithin wS.S0 [(0, 24, 32), (2, 0, 1)] &&
    wS.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && keeps wS.S0 [.rax, .rbx, .r12, .r13] &&
    wS.S0.reg .r15 == some (.ptr 0 8) && wS.S0.reg .rsp == some (.ptr 0 8) &&
    stOk wS.S1 && writesWithin wS.S1 [(0, 24, 32), (1, 0, 24), (2, 0, 1)] && popsOk wS.S1 0 pushes &&
    wS.S1.reg .rsp == some (.ptr 0 88) && loadSym wS.S1.mem 1 0 8 == .load 0 8 8 &&
    loadSym wS.S1.mem 1 8 8 == .load 0 16 8 && loadSym wS.S1.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.lit 1)) =
    true := by
  decide +kernel

theorem wG_ok : (wG.S1.reg .rax == some (.load 0 16 8) && keeps wG.S1 [.rbx, .rbp, .r12, .r13, .r14] &&
    wG.S1.reg .r15 == some (.ptr 0 8) && wG.S1.reg .rsp == some (.ptr 0 8) && wG.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.RdStrWalks
