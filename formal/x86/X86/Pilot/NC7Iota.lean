module

public import X86.Pilot.NC7Walks
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`'s ι, decided for every round (rounds 1 to 6 here, the rest in `NC7Iota2` to `NC7Iota4`)

`wI r` (484 to 518, round `r` from 1 in R10): one leaf, no condition, the state's words of each position `z < 64`
whose bit is set in round `r`'s constant complemented and every other word of lane 0 as it was: `iota r`.
-/

namespace X86.Pilot.NC7Iota

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks

@[expose] public section

/-- Word `k` of lane 0 after ι of round `r`. -/
def iotaS (r k : Nat) : Sym :=
  if ((keccakRC.getD (r - 1) 0).toNat >>> (k / 8)) % 2 = 1 then .un .not .W64 (.load 1 (8 * k) 8) else
    .load 1 (8 * k) 8

/-- Round `r`'s walk: one leaf at 518 with lane 0 as `iotaS r`, R10 still `r`. -/
def iOk (r : Nat) : Bool :=
  match wI r with
  | some [lf] => lf.stop == .at 518 && lf.conds == [] &&
    (List.range 512).all (fun k => loadSym lf.S.mem 1 (8 * k) 8 == iotaS r k) &&
    writesWithin lf.S [(1, 0, 4096)] && lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rbp == some (.ptr 0 21216) &&
    lf.S.reg .r12 == some (.ptr 1 0) && lf.S.reg .r10 == some (.lit r) &&
    [Reg64.rbx, .r13, .r14, .r15].all (fun q => lf.S.reg q == some (.reg q)) &&
    lf.S.regions == [41720, 102400, 192]
  | _ => false

theorem i_ok1 : (List.range 6).all (fun r => iOk (r + 1)) = true := by decide +kernel

end

end X86.Pilot.NC7Iota
