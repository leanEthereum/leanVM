module

public import X86.Pilot.NC10StageWalks

/-!
# `New_call_10`'s row: the walks around the calls

From `scripts/walkgen.py New_call_10 --cuts 86,116,129,157,170,208,217,264,283,335,357,393,404,414,440,464`: the
row's head (`w116`), the padding (`w283` to its first `memcpy`, `w295` to its second, `w310` after), after
`KECCAK`'s `memcpy` (`w282`), the row's tail (`w393`). Region 0 is the frame `G`, RSP at offset 8.
-/

namespace X86.Pilot.NC10RowWalks

open X86.Sym X86.Code.F.New_call_f142c997 X86.Pilot.NC10StageWalks

@[expose] public section

/-- The cuts of the row's walks. -/
def rcuts : List Nat := [39, 86, 116, 129, 157, 170, 208, 217, 264, 283, 335, 357, 393, 404, 414, 427, 440, 464]

/-- Walk `w116` from directive 116, `.LNew_call_f142c997_10:`; region 1 at `.load 0 240 8` (`n_rows`). -/
def S116 : SState := (init [392, 8] [(.rsp, .ptr 0 8)]).withAlias (.load 0 240 8) 1 0
/-- Walk `w282` from directive 282, `jmp .LNew_call_f142c997_73`. -/
def S282 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w283` from directive 283, `.LNew_call_f142c997_12:`; regions 1 at `.load 0 216 8`, 2 at `.reg .rdx`. -/
def S283 : SState := ((init [392, 8, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 216 8) 1 0).withAlias (.reg .rdx) 2 0
/-- Walk `w295` from directive 295, `movq 40(%rsp), %rcx`; regions 1 at `.load 0 200 8`, 2 at `.load 0 48 8`. -/
def S295 : SState := ((init [392, 8, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 200 8) 1 0).withAlias (.load 0 48 8) 2
    0
/-- Walk `w310` from directive 310, `movq 24(%rsp), %rbp`. -/
def S310 : SState := init [392] [(.rsp, .ptr 0 8)]
/-- Walk `w393` from directive 393, `.LNew_call_f142c997_17:`. -/
def S393 : SState := init [392] [(.rsp, .ptr 0 8)]

sym_walk w116 := run code jumps rcuts 116 S116
end

end X86.Pilot.NC10RowWalks
